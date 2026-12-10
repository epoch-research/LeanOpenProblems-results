import Submission.Trident.ClusterExtract
import Submission.Trident.ClusterQuot
import Submission.Trident.PencilError

/-!
# Packings along a sequence of nearly regular graphs

A failed center pays a fixed charge against one of the three error masses. This
lets us choose the tolerance from the square root of their combined normalized
mass, index by index: no passage to a subsequence is needed.
-/

namespace Trident.Descent
open Filter Finset SimpleGraph
open scoped Topology

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

open Classical in
/-- One local charge, irrespective of which clause of `GoodCenter` fails. -/
private theorem charge_of_not_good {k D m : ℕ} (l : V) (hgap : 10 * m < D)
    (h : ¬ GoodCenter G k D m l) :
    m * D ^ 2 ≤ (D - G.degree l) * D ^ 2 + 100 * D * badN G k l + 4 * openN G k l := by
  by_cases hh : D ≤ G.degree l + m
  · by_cases hb : 100 * badN G k l ≤ D ^ 2
    · have ht : m * (G.degree l) ^ 2 ≤ 2 * D * badN G k l + openN G k l :=
        (lt_of_not_ge (fun ht => h ⟨hh, hb, ht⟩)).le
      have hd : D ≤ 2 * G.degree l := by omega
      calc m * D ^ 2 ≤ m * (2 * G.degree l) ^ 2 := by gcongr
           _ = 4 * (m * (G.degree l) ^ 2) := by ring
           _ ≤ 4 * (2 * D * badN G k l + openN G k l) := Nat.mul_le_mul_left 4 ht
           _ ≤ _ := by nlinarith only [Nat.zero_le ((D - G.degree l) * D ^ 2),
                        Nat.zero_le (D * badN G k l)]
    · calc m * D ^ 2 ≤ D * (100 * badN G k l) := Nat.mul_le_mul (by omega) (by omega)
           _ = 100 * D * badN G k l := by ring
           _ ≤ _ := by omega
  · calc m * D ^ 2 ≤ (D - G.degree l) * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
         _ ≤ _ := by omega

open Classical in
/-- Quantitative extraction. Every uncovered vertex costs `m * D²`, while
all extracted blocks have core deficit at most `2 * m`. -/
theorem extract_packing_defect (k D m : ℕ) (hk : 1 ≤ k) (hm : 0 < m) (hgap : 10 * m < D)
    (hmax : ∀ l, G.degree l ≤ D) :
    ∃ P : Packing V k, (Fintype.card V - P.covered.card) * m * D ^ 2 ≤
      (Fintype.card V * D - vol G) * D ^ 2 + 100 * D * (∑ l : V, badN G k l) +
        4 * (∑ l : V, openN G k l) ∧
      ∀ S ∈ P.blocks, D ≤ (core G S).card + 2 * m := by
  obtain ⟨P, hcov, hcore⟩ := extract_packing G k D m hk hm hgap hmax
  refine ⟨P, ?_, hcore⟩
  let f (l : V) := (D - G.degree l) * D ^ 2 + 100 * D * badN G k l + 4 * openN G k l
  have hdef := sum_degree_deficit_add_vol G hmax
  rw [Nat.mul_comm D] at hdef
  have hsum : (∑ l : V, (D - G.degree l)) = Fintype.card V * D - vol G := by omega
  calc
    _ = ∑ _l ∈ P.coveredᶜ, (m * D ^ 2) := by simp [card_compl, mul_assoc]
    _ ≤ ∑ l ∈ P.coveredᶜ, f l := sum_le_sum fun l hl =>
      charge_of_not_good G l hgap (fun h => (mem_compl.mp hl) (hcov l h))
    _ ≤ ∑ l : V, f l := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp only [f, sum_add_distrib, ← sum_mul, ← mul_sum, hsum]

private theorem normalize_charge {n D m c v b o : ℕ} (hn : 0 < n) (hD : 0 < D) (hc : c ≤ n)
    (hv : v ≤ n * D) (h : (n - c) * m * D ^ 2 ≤ (n * D - v) * D ^ 2 + 100 * D * b + 4 * o) :
    (1 - (c : ℝ) / n) * ((m : ℝ) / D) ≤ 1 - (v : ℝ) / ((n : ℝ) * D) +
      100 * ((b : ℝ) / ((n : ℝ) * (D : ℝ) ^ 2)) + 4 * ((o : ℝ) / ((n : ℝ) * (D : ℝ) ^ 3)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hc, Nat.cast_sub hv] at h'
  calc
    _ = (((n : ℝ) - c) * m * D ^ 2) / ((n : ℝ) * (D : ℝ) ^ 3) := by field_simp
    _ ≤ (((n : ℝ) * D - v) * D ^ 2 + 100 * D * b + 4 * o) / ((n : ℝ) * (D : ℝ) ^ 3) := by
      exact div_le_div_of_nonneg_right h' (by positivity)
    _ = _ := by field_simp

/-- Round up a vanishing relative tolerance, keeping it positive even at zero error. -/
private theorem exists_error_scale (D : ℕ → ℕ) (E : ℕ → ℝ) (hD : Tendsto D atTop atTop)
    (hE : Tendsto E atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, (∀ i, 0 < m i) ∧ Tendsto (fun i => (m i : ℝ) / D i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, 10 * m i < D i ∧ E i ≤ ((m i : ℝ) / D i) ^ 2 := by
  let m (i : ℕ) := ⌊√(E i) * (D i : ℝ)⌋₊ + 1
  have hpos := hD.eventually_gt_atTop 0
  have hu : ∀ᶠ i in atTop, (m i : ℝ) / D i ≤ √(E i) + 1 / (D i : ℝ) := by
    filter_upwards [hpos] with i hi
    have hd : 0 < (D i : ℝ) := by exact_mod_cast hi
    apply (div_le_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    simp only [m, Nat.cast_add, Nat.cast_one, add_le_add_iff_right]
    exact Nat.floor_le (by positivity)
  have hinv := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hD).const_div_atTop 1
  have hm : Tendsto (fun i => (m i : ℝ) / D i) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun i => by positivity) hu (by simpa using hE.sqrt.add hinv)
  refine ⟨m, fun i => Nat.succ_pos _, hm, ?_⟩
  filter_upwards [hpos, hm.eventually_lt_const (show (0 : ℝ) < 1 / 10 by norm_num)] with i hi hsmall
  have hd : 0 < (D i : ℝ) := by exact_mod_cast hi
  have hsmall' := (div_lt_iff₀ hd).mp hsmall
  have hl : √(E i) ≤ (m i : ℝ) / D i := by
    apply (le_div_iff₀ hd).mpr
    simpa only [m, Nat.cast_add, Nat.cast_one] using
      (Nat.lt_floor_add_one (√(E i) * (D i : ℝ))).le
  constructor
  · exact_mod_cast (show 10 * (m i : ℝ) < D i by linarith)
  · calc E i ≤ max (E i) 0 := le_max_left _ _
         _ = √(E i) ^ 2 := Real.sq_sqrt'.symm
         _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hl _

open Classical in
/-- Along the original sequence, pack almost every vertex into size-`k` blocks
whose simultaneous neighborhoods have a uniform `o(D)` deficit. -/
theorem exists_packing_limit {k : ℕ} (n D : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i)))
    (hn : Tendsto n atTop atTop) (hD : Tendsto D atTop atTop) (hk : 1 ≤ k)
    (hdeg : ∀ᶠ i in atTop, ∀ l, (G i).degree l ≤ D i)
    (hvol : Tendsto (fun i => (vol (G i) : ℝ) / ((n i : ℝ) * D i)) atTop (𝓝 1))
    (hbad : Tendsto (fun i => ((∑ l, badN (G i) k l : ℕ) : ℝ) /
      ((n i : ℝ) * (D i : ℝ) ^ 2)) atTop (𝓝 0))
    (hopen : Tendsto (fun i => ((∑ l, openN (G i) k l : ℕ) : ℝ) /
      ((n i : ℝ) * (D i : ℝ) ^ 3)) atTop (𝓝 0)) :
    ∃ (P : ∀ i, Packing (Fin (n i)) k) (M : ℕ → ℕ),
      Tendsto (fun i => ((P i).covered.card : ℝ) / n i) atTop (𝓝 1) ∧
      Tendsto (fun i => (M i : ℝ) / D i) atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ S ∈ (P i).blocks, D i ≤ (core (G i) S).card + M i := by
  let E (i : ℕ) : ℝ := 1 - (vol (G i) : ℝ) / ((n i : ℝ) * D i) +
    100 * (((∑ l, badN (G i) k l : ℕ) : ℝ) / ((n i : ℝ) * (D i : ℝ) ^ 2)) +
    4 * (((∑ l, openN (G i) k l : ℕ) : ℝ) / ((n i : ℝ) * (D i : ℝ) ^ 3))
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, sub_self, mul_zero, add_zero] using
      ((((tendsto_const_nhds (x := (1 : ℝ))).sub hvol).add (hbad.const_mul 100)).add
        (hopen.const_mul 4))
  obtain ⟨m, hmpos, hm, hscale⟩ := exists_error_scale D E hD hE
  let R (i : ℕ) (Q : Packing (Fin (n i)) k) : Prop :=
    (1 - (Q.covered.card : ℝ) / n i) * ((m i : ℝ) / D i) ≤ E i ∧
      ∀ S ∈ Q.blocks, D i ≤ (core (G i) S).card + 2 * m i
  let (i : ℕ) : Nonempty (Packing (Fin (n i)) k) := ⟨⟨∅, by simp, by simp⟩⟩
  let P (i : ℕ) := Classical.epsilon (R i)
  have hP : ∀ᶠ i in atTop, R i (P i) := by
    filter_upwards [hn.eventually_gt_atTop 0, hscale, hdeg] with i hni hs hd
    obtain ⟨Q, hmass, hcore⟩ := extract_packing_defect (G i) k (D i) (m i) hk (hmpos i) hs.1 hd
    have hv := sum_degree_deficit_add_vol (G i) hd
    simp only [Fintype.card_fin] at hv hmass
    rw [Nat.mul_comm (D i)] at hv
    have hc : Q.covered.card ≤ n i := by simpa using card_le_univ Q.covered
    refine Classical.epsilon_spec (p := R i) ⟨Q, ?_, hcore⟩
    exact normalize_charge hni (by have := hs.1; omega) hc (by omega) hmass
  have hu : ∀ᶠ i in atTop, 1 - ((P i).covered.card : ℝ) / n i ≤ (m i : ℝ) / D i := by
    filter_upwards [hP, hscale, hD.eventually_gt_atTop 0] with i hp hs hDi
    apply le_of_mul_le_mul_right (a := (m i : ℝ) / D i) _
      (div_pos (Nat.cast_pos.mpr (hmpos i)) (Nat.cast_pos.mpr hDi))
    simpa only [sq] using hp.1.trans hs.2
  refine ⟨P, fun i => 2 * m i, ?_, ?_, hP.mono fun _ h => h.2⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun i => 1 - (m i : ℝ) / D i)
      (h := fun _ => 1) (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm)
      tendsto_const_nhds (hu.mono fun i hi => by linarith)
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    exact (div_le_one (Nat.cast_pos.mpr hi)).mpr <| Nat.cast_le.mpr <| by
      simpa using card_le_univ (P i).covered
  · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_zero] using hm.const_mul (2 : ℝ)

end Trident.Descent
