import Submission.PrEstRecip

/-!
Elementary Euler products for the interval sieve. We take logarithms, use
`log(p / (p-1)) ≤ 1 / (p-1)`, and compare with the sum of `1/p` from partial
summation. The correction is bounded by telescoping over all integers; the
possible prime at the *included* lower endpoint is handled separately.
-/

set_option autoImplicit false
noncomputable section
namespace E970
open Real Finset Filter

namespace PrEst

/-- Dominate the correction on an arbitrary subset by a telescoping sum. -/
private lemma reciprocal_correction {z N : ℕ} (hz : 1 < (z:ℝ)) (hzN : z ≤ N)
    {S : Finset ℕ} (hS : S ⊆ Icc z N) :
    (∑ p ∈ S, 1 / ((p:ℝ)-1)) - ∑ p ∈ S, 1 / (p:ℝ) ≤ 1 / ((z:ℝ)-1) := by
  rw [← sum_sub_distrib]
  refine (sum_le_sum_of_subset_of_nonneg hS ?_).trans ?_
  · intro p hp _
    have hp1 : 1 < (p:ℝ) := hz.trans_le (Nat.cast_le.mpr (mem_Icc.mp hp).1)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  · have ht := sum_Icc_sub hzN (fun n : ℕ ↦ 1 / ((n:ℝ)-1))
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, sum_sub_distrib] at ht
    rw [sum_sub_distrib]
    linarith [show 0 ≤ 1 / (N:ℝ) by positivity]

private lemma sum_inv_sub_one {z : ℕ} {x : ℝ} (hz : 1 < (z:ℝ)) (hx : (z:ℝ) ≤ x) :
    ∑ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), 1 / ((p:ℝ)-1) ≤
      (∑ p ∈ pr z x, 1 / (p:ℝ)) + 2 / log z := by
  have hz0 : 0 < (z:ℝ) := by linarith
  have hx0 := hz0.le.trans hx
  let S := (pr 0 x).filter (fun p ↦ z ≤ p)
  have hs : S ⊆ Icc z ⌊x⌋₊ := by
    intro p hp
    obtain ⟨hp, hzp⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hzp, (Nat.le_floor_iff hx0).mpr (mem_pr.mp hp).2.2⟩
  have hs' : S ⊆ insert z (pr z x) := by
    intro p hp
    obtain ⟨hp, hzp⟩ := mem_filter.mp hp
    refine mem_insert.mpr ?_
    rcases hzp.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_pr.mpr ⟨(mem_pr.mp hp).1, Nat.cast_lt.mpr h, (mem_pr.mp hp).2.2⟩)
  have he : (∑ p ∈ S, 1 / (p:ℝ)) ≤ ∑ p ∈ insert z (pr z x), 1 / (p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ ↦ by positivity)
  rw [sum_insert (by simp : z ∉ pr z x)] at he
  have hc := reciprocal_correction hz ((Nat.le_floor_iff hx0).mpr hx) hs
  have hl := log_le_sub_one_of_pos hz0
  have h1 := one_div_le_one_div_of_le (log_pos hz) hl
  have h2 := one_div_le_one_div_of_le (log_pos hz) (log_le_self hz0.le)
  change (∑ p ∈ S, 1 / ((p:ℝ)-1)) ≤ _
  rw [show (2:ℝ) / log z = 1 / log z + 1 / log z by ring]
  linarith only [he, hc, h1, h2]

private lemma factor_log_bound {z : ℕ} {x : ℝ} (hz : 1 < (z:ℝ)) (hx : (z:ℝ) ≤ x) :
    log (∏ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), ((p:ℝ) / (p-1))) ≤
      (∑ p ∈ pr z x, 1 / (p:ℝ)) + 2 / log z := by
  have hp : ∀ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), 1 < (p:ℝ) :=
    fun p h ↦ hz.trans_le (Nat.cast_le.mpr (mem_filter.mp h).2)
  rw [Real.log_prod (fun p h ↦ by have := hp p h; exact
    (div_pos (by linarith) (by linarith) : 0 < (p:ℝ) / (p-1)).ne')]
  refine le_trans (sum_le_sum ?_) (sum_inv_sub_one hz hx)
  intro p h
  have hp1 := hp p h
  have hpos : 0 < (p:ℝ) / (p-1) := div_pos (by linarith) (by linarith)
  apply (log_le_sub_one_of_pos hpos).trans
  have hd : (p:ℝ)-1 ≠ 0 := by linarith
  exact le_of_eq (by field_simp; ring)

end PrEst

/-- Ratio of Euler products, uniformly over every upper endpoint `x ≥ z`. -/
theorem mert_prod : MertProd := by
  intro ε hε
  obtain ⟨C, hC, hrec⟩ := PrEst.reciprocal_pr
  have hε' : 0 < log (1+ε) := log_pos (by linarith)
  have ht : Tendsto (fun z : ℕ ↦ log z) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((C+2) / log (1+ε))),
    eventually_gt_atTop 1] with z hlarge hz
  intro x hx
  have hz1 : 1 < (z:ℝ) := Nat.one_lt_cast.mpr hz
  have hlz := log_pos hz1
  have hlx := log_pos (hz1.trans_le hx)
  have he : (C+2) / log z ≤ log (1+ε) := by
    rw [div_le_iff₀ hlz, mul_comm]
    exact (div_le_iff₀ hε').mp hlarge
  have hp : 0 < ∏ p ∈ (pr 0 x).filter (fun p ↦ z ≤ p), ((p:ℝ) / (p-1)) := by
    refine prod_pos fun p h ↦ ?_
    have hp1 : 1 < (p:ℝ) := hz1.trans_le (Nat.cast_le.mpr (mem_filter.mp h).2)
    exact div_pos (by linarith) (by linarith)
  rw [← log_le_log_iff hp (by positivity), log_div (by positivity) hlz.ne',
    log_mul (by positivity) hlx.ne']
  apply (PrEst.factor_log_bound hz1 hx).trans
  have hr := (abs_le.mp (hrec z x hz1 hx)).2
  rw [add_div] at he
  linarith only [he, hr]

end E970
