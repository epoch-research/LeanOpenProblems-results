import Submission.ECore

/-! A pigeonhole bound for excess valuations. -/

namespace E126

theorem exists_excess {S : Finset ℕ} {a c : ℕ} {D : ℝ} (hS : S.Nonempty)
    (hD : 4 * Real.log 2 ≤ D)
    (hgap : D / 2 ≤ ∑ p ∈ S, (wp p a c : ℝ) * L p) :
    ∃ p ∈ S, D / (4 * (S.card : ℝ)) ≤ ((wp p a c : ℝ) - (if p = 2 then 1 else 0)) * L p := by
  classical
  by_contra! h
  have hconst : (∑ p ∈ S, ((if p = 2 then (1:ℝ) else 0) * L p)) ≤ Real.log 2 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', L]
    split <;> norm_num <;> positivity
  have hs := Finset.sum_lt_sum_of_nonempty hS h
  simp_rw [sub_mul, Finset.sum_sub_distrib] at hs
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hcancel : (S.card : ℝ) * (D / (4 * S.card)) = D / 4 := by field_simp
  rw [hcancel] at hs
  linarith

end E126
