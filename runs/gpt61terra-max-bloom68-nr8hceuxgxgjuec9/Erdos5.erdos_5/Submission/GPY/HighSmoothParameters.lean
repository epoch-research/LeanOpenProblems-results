import Submission.GPY.HighSmoothTail
import Submission.GPY.Parameters

/-!
# Why high smoothing alone cannot close the critical GPY argument

The elementary high-smoothing threshold is much larger than the tuple size.
For such a single monomial weight, the GPY coefficient is strictly below 1,
so the `1/4` sieve exponent cannot overcome the negative mass term for small
windows.  This makes the need for modified weights or sharper tails explicit.
-/

namespace GPY.HighSmoothParameters
open GPY.Parameters GPY.HighSmoothTail GPY.GrowingRadius

/-- The high-smoothing threshold is at least twice the tuple size. -/
theorem threshold_ge_twice (k : ℕ) : 2 * k ≤ smoothThreshold k := by
  have ha : 2 * k ≤ radiusExponent k := by
    dsimp [radiusExponent]
    omega
  have hb : radiusExponent k ≤ radiusExponent k * (7 * k + 2) := by
    simpa using Nat.mul_le_mul_left (radiusExponent k) (show 1 ≤ 7 * k + 2 by omega)
  exact ha.trans hb

/-- A single GPY coefficient is strictly below 1 if the smoothing degree is
at least twice the tuple size. -/
theorem coefficient_lt_one_of_twice_le (k ell : ℕ) (h : 2 * k ≤ ell) :
    coefficient k ell < 1 := by
  let a : ℝ := k
  let b : ℝ := ell
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hba : 2 * a ≤ b := by dsimp [a, b]; exact_mod_cast h
  have hd₁ : 0 < a + 2 * b + 1 := by positivity
  have hd₂ : 0 < b + 1 := by positivity
  have hm : 0 ≤ b * (b - 2 * a) := mul_nonneg hb (by linarith)
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  unfold coefficient
  change (2 * a / (a + 2 * b + 1)) * ((2 * b + 1) / (b + 1)) < 1
  rw [div_mul_div_comm]
  apply (div_lt_one (mul_pos hd₁ hd₂)).2
  nlinarith

/-- Therefore the elementary high-smoothing regime cannot itself produce
the coefficient approaching four which is needed for zero gaps. -/
theorem high_smoothing_coefficient_lt_one (k ell : ℕ) (h : smoothThreshold k ≤ ell) :
    coefficient k ell < 1 :=
  coefficient_lt_one_of_twice_le k ell ((threshold_ge_twice k).trans h)

/-- At any subcritical `1/4` sieve exponent, a window parameter at most
`3/4` cannot make the one-monomial leading coefficient positive. -/
theorem high_smoothing_leading_nonpos (k ell : ℕ) (h : smoothThreshold k ≤ ell)
    (eta δ : ℝ) (heta : eta ≤ 3 / 4) (hδ : 0 ≤ δ) :
    eta + coefficient k ell * (1 / 4 - δ) - 1 ≤ 0 := by
  have hc := high_smoothing_coefficient_lt_one k ell h
  have hc0 := (coefficient_nonneg_lt_four k ell).1
  have hmul := mul_nonneg hc0 hδ
  nlinarith

#print axioms threshold_ge_twice
#print axioms coefficient_lt_one_of_twice_le
#print axioms high_smoothing_coefficient_lt_one
#print axioms high_smoothing_leading_nonpos
end GPY.HighSmoothParameters
