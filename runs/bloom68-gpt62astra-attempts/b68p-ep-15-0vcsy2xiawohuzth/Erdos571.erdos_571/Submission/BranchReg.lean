import Submission.BranchInterfaces
import Submission.BranchRegDensity

/-! # Almost-regular subgraph extraction

After removing high-degree vertices, maximize ordered edge mass minus a
linear vertex penalty. The positive maximum is attained on a nonempty set,
and comparison with the deletion of one vertex gives a lower degree bound.
-/

noncomputable section
namespace Erdos571.Branch
open Finset SimpleGraph
open Regularization

open Filter in
/-- The gain from the superlinear exponent absorbs the number of parts. -/
private lemma partition_budget {y : ℝ} (hy : 0 < y) :
    ∃ k : ℕ, 0 < k ∧ (k : ℝ) * (3 / (k : ℝ))^(1+y) ≤ 1/4 := by
  have ev := ((tendsto_rpow_atTop hy).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (4 * 3^(1+y))
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop (1 : ℕ)).and ev).exists
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨k, hk, ?_⟩
  change 4 * 3^(1+y) ≤ (k : ℝ)^y at h
  rw [Real.div_rpow (by norm_num) hk'.le, Real.rpow_add hk' 1 y, Real.rpow_one]
  calc
    (k : ℝ) * (3^(1+y) / (k * (k : ℝ)^y)) = 3^(1+y) / (k : ℝ)^y := by field_simp
    _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hk' y) (by norm_num)]; linarith

/-- With two orientations per edge, removing `v` costs at most twice its
internal degree. A maximizer with positive surplus therefore has minimum
internal degree at least `δ/2`. -/
private lemma prune {V : Type} (G : SimpleGraph V) (B : Finset V) (δ : ℝ)
    (hB : δ * B.card < mass G B) :
    ∃ T ⊆ B, T.Nonempty ∧ ∀ v ∈ T, δ ≤ 2 * (degIn G T v : ℝ) := by
  classical
  let surplus (T : Finset V) : ℝ := mass G T - δ * T.card
  obtain ⟨T, hT, hbest⟩ := B.powerset.exists_max_image surplus B.powerset_nonempty
  have hTB := mem_powerset.mp hT
  have hpos : 0 < surplus T := (sub_pos.mpr hB).trans_le (hbest B (mem_powerset.mpr Subset.rfl))
  refine ⟨T, hTB, ?_, ?_⟩
  · apply nonempty_of_ne_empty
    rintro rfl
    simp [surplus, mass] at hpos
  · intro v hv
    have hdel := hbest (T.erase v) (mem_powerset.mpr ((erase_subset ..).trans hTB))
    have cost : (mass G T : ℝ) ≤ mass G (T.erase v) + 2 * (degIn G T v : ℝ) := by
      exact_mod_cast (show mass G T ≤ mass G (T.erase v) + 2 * degIn G T v by
        simpa only [sdiff_singleton_eq_erase, interedges_sum G {v} T, sum_singleton] using
          discard_cost G T {v})
    have size : ((T.erase v).card : ℝ) + 1 = T.card := by exact_mod_cast card_erase_add_one hv
    dsimp only [surplus] at hdel
    linarith only [hdel, cost, congrArg (δ * ·) size]

/-- Convert internal neighbor counts to the `Nat.card` degree of the interface. -/
private lemma induced_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (T : Finset V) (v : T) : degree (G.induce (T : Set V)) v = degIn G T v := by
  classical
  have h := congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (T : Set V)) v)
  have e : G.neighborFinset v.val ∩ T = T.filter (G.Adj v.val) := by ext; simp [and_comm]
  rw [card_map, toFinset_coe, e] at h
  simpa only [degree, degIn, card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree,
    ← Nat.card_eq_fintype_card] using h

/-- Uniform almost-regularization for superlinear edge density. -/
theorem regLaw : RegLaw := by
  classical
  intro y hy _hy₁
  obtain ⟨k, hk, budget⟩ := partition_budget hy
  refine ⟨8*k, by positivity, ?_⟩
  intro A
  let C := k + 8*A
  refine ⟨C, ?_⟩
  intro V _ G he
  obtain ⟨S, ρ, hρ, hm, hM, hdom⟩ := maximize G (by linarith : 0 < 1+y) (Nat.cast_nonneg C) he
  have hkρ : (k : ℝ) < ρ := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_right k (8*A)) hρ
  have hAρ : 8*(A : ℝ) < ρ := lt_of_le_of_lt (by exact_mod_cast Nat.le_add_left (8*A) k) hρ
  have hρp := (Nat.cast_nonneg k).trans_lt hkρ
  have hm' : 0 < (S.card : ℝ) := by exact_mod_cast hm
  have hpow : 1 ≤ (S.card : ℝ)^y := Real.one_le_rpow (by exact_mod_cast hm) hy.le
  let d := ρ * (S.card : ℝ)^y
  have hd : 0 < d := mul_pos hρp (Real.rpow_pos_of_pos hm' _)
  have avg : (mass G S : ℝ) = S.card * d := by
    rw [hM, Real.rpow_add hm', Real.rpow_one]; dsimp only [d]; ring
  -- The maximizing set is large enough for the prescribed number of parts.
  have hρd : ρ ≤ d := le_mul_of_one_le_right hρp.le hpow
  have hdm : d ≤ S.card := by
    apply le_of_mul_le_mul_left (a := (S.card : ℝ)) _ hm'
    rw [← avg]
    exact_mod_cast G.card_interedges_le_mul S S
  have hkS : k ≤ S.card := by exact_mod_cast hkρ.le.trans (hρd.trans hdm)
  obtain ⟨B, hBS, hBm, hdeg⟩ := trim G hy hρp hk budget S hkS hM hdom
  have hBS' : (B.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hBS
  have hsurplus : (d / 4) * B.card < mass G B := by
    nlinarith only [hBm, avg, mul_pos hm' hd, mul_le_mul_of_nonneg_left hBS' hd.le]
  obtain ⟨T, hTB, hne, hlo⟩ := prune G B (d / 4) hsurplus
  have hTS := hTB.trans hBS
  have hi (v : V) (hv : v ∈ T) : (degIn G T v : ℝ) ≤ k*d := calc
    _ ≤ (degIn G S v : ℝ) := by exact_mod_cast card_le_card (filter_subset_filter (G.Adj v) hTS)
    _ ≤ _ := hdeg v (hTB hv)
  have low (v : V) (hv : v ∈ T) : d ≤ 8 * (degIn G T v : ℝ) := by linarith only [hlo v hv]
  obtain ⟨w, hw, hmax⟩ := T.exists_max_image (degIn G T) hne
  let D := degIn G T w
  have hDw : ρ * (S.card : ℝ)^y ≤ 8 * (D : ℝ) := low w hw
  have large : (A : ℝ)*(S.card : ℝ)^y < D := by
    linarith only [mul_lt_mul_of_pos_right hAρ (Real.rpow_pos_of_pos hm' y), hDw]
  refine ⟨↥T, inferInstance, G.induce (T : Set V), D, (Copy.induce G _).isContained,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v
    rw [induced_degree]
    exact hmax v v.prop
  · intro v
    rw [induced_degree]
    have h : (D : ℝ) ≤ (8 * (k : ℝ)) * degIn G T v := by
      nlinarith only [hi w hw, mul_le_mul_of_nonneg_left (low v v.prop) (Nat.cast_nonneg k)]
    exact_mod_cast h
  · rw [Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast card_le_card hTS) hy.le) (Nat.cast_nonneg A)).trans_lt large
  · exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg A) hpow).trans_lt large
  · simpa using hne.card_pos

end Erdos571.Branch
