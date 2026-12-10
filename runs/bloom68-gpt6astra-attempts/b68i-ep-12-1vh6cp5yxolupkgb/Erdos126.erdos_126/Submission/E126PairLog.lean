import Submission.E126Height
import Submission.E126PairArithmetic

/-! The pair-height comparison in CORE_PROOF (14), with no square-root or parity split. -/
namespace E126Architecture

lemma flat_log_bounds {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (1/2 : ℝ) * Real.log (max u v : ℕ) ≤ Real.log (flat (u+v) : ℕ) ∧
      Real.log (flat (u+v) : ℕ) ≤ Real.log (max u v : ℕ) + Real.log 2 := by
  obtain ⟨hl, hr⟩ := flat_sum_height_bounds hu hv
  have hHnat : 0 < max u v := hu.trans_le (le_max_left _ _)
  have hfnat : 0 < flat (u+v) := by nlinarith
  have hH : (0 : ℝ) < (max u v : ℕ) := by exact_mod_cast hHnat
  have hf : (0 : ℝ) < (flat (u+v) : ℕ) := by exact_mod_cast hfnat
  have hlow : Real.log (max u v : ℕ) ≤ Real.log ((flat (u+v) : ℝ)^2) :=
    Real.log_le_log hH (by exact_mod_cast hl)
  rw [Real.log_pow] at hlow
  norm_num only [Nat.cast_ofNat] at hlow
  have hupp : Real.log (flat (u+v) : ℕ) ≤ Real.log (2 * ((max u v : ℕ) : ℝ)) :=
    Real.log_le_log hf (by exact_mod_cast hr)
  rw [Real.log_mul (by norm_num) hH.ne'] at hupp
  constructor <;> linarith

lemma rational_pair_log_bounds {q : ℚ} (hq : 0 < q) :
    (1/2 : ℝ) * Height.logHeight₁ q ≤ Real.log (flat (q.num.natAbs + q.den) : ℕ) ∧
      Real.log (flat (q.num.natAbs + q.den) : ℕ) ≤ Height.logHeight₁ q + Real.log 2 := by
  have hu : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  simpa only [Rat.logHeight₁_eq_log_max] using flat_log_bounds hu q.den_pos

end E126Architecture
