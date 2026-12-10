import Submission.Trident.Tri
import Submission.NonFano.BinaryPlane

/-! # Lower bound along the binary-plane subsequence

Blowing up each vertex of a binary polarity graph into 25 independent twins
multiplies the edge count by 625. The forward cap test rules out an ordinary
trident copy in this lift, since its projection would contain the non-Fano pattern.
-/

namespace Trident
open SimpleGraph Finset

/-- The two presentations of the incidence table agree on every flag. -/
theorem trident_F2_inc_eq : ∀ (p : Fin 7) (l : Fin 8), F2Inc p l ↔ p ∈ NonFano.row l := by
  decide +kernel

namespace Peak
variable {V : Type*} (Q : SimpleGraph V)

/-- A globally injective flag assignment is exactly an ordinary copy of the pattern. -/
theorem pattern_isContained_iff_flags :
    NonFano.pattern ⊑ Q ↔ ∃ f : (Fin 7 ⊕ Fin 8) ↪ V, F2Flags Q f := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toEmbedding, fun p l hp ↦ ?_⟩
    exact e.toHom.map_rel' (show NonFano.pattern.Adj (.inl p) (.inr l) from
      (trident_F2_inc_eq p l).mp hp)
  · rintro ⟨f, hf⟩
    refine ⟨{ toHom := ⟨f, ?_⟩, injective' := f.injective }⟩
    rintro (p|l) (q|m) h
    · exact False.elim h
    · exact hf p m ((trident_F2_inc_eq p m).mpr h)
    · exact (hf q l ((trident_F2_inc_eq q l).mpr h)).symm
    · exact False.elim h

/-- Two different common neighbors of distinct vertices give an ordinary four-cycle. -/
theorem w_le_one_of_cycle_four_free [Fintype V] (hQ : (cycleGraph 4).Free Q)
    (x y : V) (hxy : x ≠ y) : w Q x y ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  obtain ⟨hxa, hya⟩ := mem_cn.mp ha
  obtain ⟨hxb, hyb⟩ := mem_cn.mp hb
  by_contra hab
  let f : Fin 4 → V := ![x, a, y, b]
  apply hQ
  refine ⟨{ toHom := ⟨f, ?_⟩, injective' := ?_ }⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> first
      | exact hxa | exact hxa.symm | exact hya | exact hya.symm
      | exact hxb | exact hxb.symm | exact hyb | exact hyb.symm
      | exact False.elim (by revert e; decide)
  · intro i j
    change f i = f j → i = j
    fin_cases i <;> fin_cases j <;>
      simp [f, hxy, hab, hxa.ne, hya.ne, hxb.ne, hyb.ne, hxy.symm, Ne.symm hab,
        hxa.ne.symm, hya.ne.symm, hxb.ne.symm, hyb.ne.symm]

/-- The 25-sheet lift of any graph avoiding both obstructions is trident-free. -/
theorem tri_free_blow [Fintype V] (hC : (cycleGraph 4).Free Q) (hF : NonFano.pattern.Free Q) :
    tri.graph.Free (blow 25 Q) := fun he ↦
  hF ((pattern_isContained_iff_flags Q).mpr
    (tri_cap_forward Q (w_le_one_of_cycle_four_free Q hC) he))

open scoped Classical in
/-- Every neighbor of the parent contributes an entire fiber to a twin's neighborhood. -/
theorem degree_blow [Fintype V] (s : ℕ) (v : V × Fin s) :
    (blow s Q).degree v = s * Q.degree v.1 := by
  have h : (blow s Q).neighborFinset v = Q.neighborFinset v.1 ×ˢ (univ : Finset (Fin s)) := by
    ext z
    simp
  rw [← card_neighborFinset_eq_degree, h, card_product, card_univ, Fintype.card_fin,
    card_neighborFinset_eq_degree, Nat.mul_comm]

open scoped Classical in
/-- An ordinary base edge has one lift for each independent choice of its two sheets. -/
theorem card_edgeFinset_blow [Fintype V] (s : ℕ) :
    (blow s Q).edgeFinset.card = s ^ 2 * Q.edgeFinset.card := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_prod_type]
  simp only [degree_blow]
  change (∑ v : V, ∑ _ : Fin s, s * Q.degree v) = _
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum,
    sum_degrees_eq_twice_card_edges]
  ring

end Peak

/-- Finite peak bound on the orders `25 * 4^k`. The factor of five over the
normalized density of the binary base is `25^2 / 25^(3/2)`. -/
theorem peak_lower (k : ℕ) (hk : 0 < k) :
    5 * (1 - (1 / 2 : ℝ) ^ k) ≤
      2 * (extremalNumber (25 * 4 ^ k) tri.graph : ℝ) / ((25 * 4 ^ k : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  classical
  obtain ⟨Q, hC, hF, hE⟩ := NonFano.BinaryPlane.high_subsequence_real k hk
  have hmax : 625 * Q.edgeFinset.card ≤ extremalNumber (25 * 4 ^ k) tri.graph := by
    simpa only [Peak.card_edgeFinset_blow, Fintype.card_prod, Fintype.card_fin,
      show (25 : ℕ) ^ 2 = 625 by decide, Nat.mul_comm (4 ^ k) 25] using
      card_edgeFinset_le_extremalNumber (Peak.tri_free_blow Q hC hF)
  have hmaxR : 625 * (Q.edgeFinset.card : ℝ) ≤ (extremalNumber (25 * 4 ^ k) tri.graph : ℝ) := by
    exact_mod_cast hmax
  have h25 : (25 : ℝ) ^ (3 / 2 : ℝ) = 125 := by
    rw [Real.rpow_div_two_eq_sqrt _ (by norm_num), Real.rpow_ofNat]
    norm_num
  have hden : ((25 * 4 ^ k : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
      125 * ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ) := by
    push_cast
    rw [Real.mul_rpow (by norm_num) (by positivity), h25]
  have hbase := (le_div_iff₀ (by positivity : 0 < ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ))).mp hE
  rw [hden, le_div_iff₀ (by positivity)]
  linarith only [hbase, hmaxR]

open Filter
open scoped Topology in
/-- Every coefficient below five is eventually attained along the peak orders. -/
theorem eventually_lt_peak (b : ℝ) (hb : b < 5) :
    ∀ᶠ k : ℕ in atTop, b < 2 * (extremalNumber (25 * 4 ^ k) tri.graph : ℝ) /
      ((25 * 4 ^ k : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
  have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hlim : Tendsto (fun k : ℕ ↦ 5 * (1 - (1 / 2 : ℝ) ^ k)) atTop (𝓝 5) := by
    simpa using (hg.const_sub 1).const_mul 5
  filter_upwards [hlim.eventually_const_lt hb, eventually_gt_atTop (0 : ℕ)] with k hbk hk
  exact hbk.trans_le (peak_lower k hk)

end Trident
