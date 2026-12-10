import Submission.FactorLogs

/-! # Converting a good partner bound to individual prime-weight estimates -/

namespace Erdos126.Poly

/-- If all normalized-sum weights for a witness are small, then its size is
controlled by the partner's, and each prime-power in the partner but not the
witness has small logarithmic weight. -/
lemma bounds_of_good (S : Finset ℕ) (x c : ℕ) (hx : 0<x) (hc : 0<c) (D : ℝ)
    (h : Real.log ((x+c:ℕ):ℝ) ≤ ∑ p ∈ S, min (wt p x) (wt p c) + D + Real.log 2) :
    (Real.log x ≤ Real.log c + D + Real.log 2) ∧
    (Real.log c ≤ ∑ p ∈ S, wt p c + D + Real.log 2) ∧
    (∀ p ∈ S, ¬p∣x → wt p c ≤ D+Real.log 2) := by
  have hx' : Real.log x ≤ Real.log ((x+c:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast Nat.le_add_right x c)
  have hc' : Real.log c ≤ Real.log ((x+c:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast hc) (by exact_mod_cast Nat.le_add_left c x)
  have hsum (U : Finset ℕ) : ∑ q ∈ U, min (wt q x) (wt q c) ≤ ∑ q ∈ U, wt q c :=
    Finset.sum_le_sum fun _ _ => min_le_right ..
  have hle := sum_wt_le S c hc
  refine ⟨by linarith [hsum S], by linarith [hsum S], ?_⟩
  intro p hp hpx
  have hzero : wt p x = 0 := by simp [wt, Nat.factorization_eq_zero_of_not_dvd hpx]
  have hnonneg : 0 ≤ wt p c := by unfold wt; positivity [Real.log_natCast_nonneg]
  have hmin : min (wt p x) (wt p c) = 0 := by rw [hzero, min_eq_left hnonneg]
  have hsum' := hsum (S.erase p)
  rw [Finset.sum_erase_eq_sub hp, Finset.sum_erase_eq_sub hp] at hsum'
  linarith

end Erdos126.Poly
