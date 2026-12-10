import Mathlib

/-! The polynomial surviving the equal-index-sum fourth moment is nonconstant.
This file works algebraically, without a trigonometric branch for the angle. -/
namespace HNAuditPhase
open Polynomial
open Polynomial.Chebyshev hiding C
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K]

private lemma doubled_eval (z : K) (hz : z ≠ 0) (a : ℤ) :
    2 * (T K a).eval ((z+z⁻¹)/2) = z^a + z^(-a) := by
  induction a using Polynomial.Chebyshev.induct' with
  | zero => simp; ring
  | one => simp; ring
  | neg a ih => simpa [add_comm] using ih
  | add_two a h1 h0 =>
    simp only [T_add_two,eval_sub,eval_mul,eval_ofNat,eval_X]
    let t := (z+z⁻¹)/2
    have hs : 2*t=z+z⁻¹ := by dsimp [t]; ring
    have h2 : (z + z⁻¹) * (z ^ ((a:ℤ)+1) + z ^ (-((a:ℤ)+1))) -
        (z ^ (a:ℤ) + z ^ (-(a:ℤ))) = z ^ ((a:ℤ)+2) + z ^ (-((a:ℤ)+2)) := by
      simp only [zpow_add₀ hz,zpow_neg,zpow_ofNat,pow_two,mul_inv_rev]
      field_simp; ring
    calc 2 * (2 * t * _ - _) = (2*t) * (2*(T K ((a:ℤ)+1)).eval t) - 2*(T K (a:ℤ)).eval t := by ring
         _ = _ := by rw [hs,h1,h0]; exact h2

private lemma two_parent_phase (z : K) (hz : z≠0) (i k : ℤ) :
    z^(2*i) + z^(2*k) = z^(i+k) * (2*(T K (i-k)).eval ((z+z⁻¹)/2)) := by
  rw [doubled_eval _ hz,mul_add,←zpow_add₀ hz,←zpow_add₀ hz]
  congr 2 <;> ring

/-- The Chebyshev cancellation identity used inside the integral, for arbitrary lengths. -/
theorem balanced_phase (z : K) (hz : z≠0) (i k j l : ℤ) (hs : i+k=j+l) :
    z^(2*i) + z^(2*k) - (z^(2*j) + z^(2*l)) =
      z^(i+k) * (2*(T K (i-k) - T K (j-l)).eval ((z+z⁻¹)/2)) := by
  rw [two_parent_phase _ hz i k,two_parent_phase _ hz j l,←hs,eval_sub]; ring

/-- The difference on the right really has positive degree in the unbalanced case;
one index difference may be zero. -/
theorem balanced_phase_nonconstant (i k j l : ℤ) (hs : i+k=j+l)
    (hne : ¬((i=j ∧ k=l) ∨ (i=l ∧ k=j))) :
    0 < (T K (i-k) - T K (j-l)).natDegree := by
  have hab : (i-k).natAbs ≠ (j-l).natAbs := by
    intro h
    rcases Int.natAbs_eq_natAbs_iff.mp h with h|h <;> omega
  rcases lt_or_gt_of_ne hab with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by simpa using h),natDegree_T]; omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h),natDegree_T]; omega

end HNAuditPhase
