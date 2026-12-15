import Submission.GPY.SiegelNoZero

/-!
# Real-power bookkeeping for the exceptional-zero comparison

This elementary lemma separates the fixed exceptional conductor from the
variable conductor and absorbs two small-power upper bounds into a prescribed
arbitrary exponent.
-/

open Complex Real Filter Finset Set
open scoped Topology BigOperators
set_option maxHeartbeats 12000000
namespace GPY.SiegelPowerCompare

/-- If a positive residue is bounded by two small-power factors times a
variable value, then that value has the displayed power-law lower bound. -/
theorem amplified_power_lower (A K a b U B r d ε z : ℝ)
    (hA : 0 < A) (hK : 0 < K) (ha : 0 < a) (hb : 1 ≤ b)
    (hU : 0 < U) (hB : 0 < B) (hz : 0 ≤ z) (hexp : r + 2 * d ≤ ε)
    (hbase : A / (K * (a * b)) ^ r ≤ (U * (a * b) ^ d) ^ (2 : ℕ) * (B * z)) :
    (A / ((K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B)) / b ^ ε ≤ z := by
  have hbp : 0 < b := by linarith
  have hbasepow : 0 < (K * (a * b)) ^ r := Real.rpow_pos_of_pos (by positivity) _
  have hCpos : 0 < (K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B := by positivity
  have hbexp : 0 < b ^ ε := Real.rpow_pos_of_pos hbp _
  have hsq (t : ℝ) (ht : 0 < t) : t ^ (2 * d) = (t ^ d) ^ (2 : ℕ) := by
    rw [show 2 * d = d + d by ring, Real.rpow_add ht, pow_two]
  have hbadd : b ^ (r + 2 * d) = b ^ r * (b ^ d) ^ (2 : ℕ) := by
    rw [Real.rpow_add hbp, hsq b hbp]
  have hdeneq : (K * (a * b)) ^ r * (U * (a * b) ^ d) ^ (2 : ℕ) * B =
      ((K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B) * b ^ (r + 2 * d) := by
    rw [show K * (a * b) = (K * a) * b by ring,
      Real.mul_rpow (mul_nonneg hK.le ha.le) hbp.le, Real.mul_rpow ha.le hbp.le,
      hsq a ha, hbadd]
    ring
  have hdenle : (K * (a * b)) ^ r * (U * (a * b) ^ d) ^ (2 : ℕ) * B ≤
      ((K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B) * b ^ ε := by
    rw [hdeneq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb hexp) hCpos.le
  have hnum : A ≤ (K * (a * b)) ^ r * (U * (a * b) ^ d) ^ (2 : ℕ) * B * z := by
    have h := (div_le_iff₀ hbasepow).mp hbase
    nlinarith
  have hbound : A ≤ (((K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B) * b ^ ε) * z :=
    hnum.trans (mul_le_mul_of_nonneg_right hdenle hz)
  calc
    _ = A / (((K * a) ^ r * U ^ (2 : ℕ) * a ^ (2 * d) * B) * b ^ ε) := by ring
    _ ≤ z := (div_le_iff₀ (mul_pos hCpos hbexp)).2 (by simpa [mul_comm] using hbound)

#print axioms amplified_power_lower
end GPY.SiegelPowerCompare
