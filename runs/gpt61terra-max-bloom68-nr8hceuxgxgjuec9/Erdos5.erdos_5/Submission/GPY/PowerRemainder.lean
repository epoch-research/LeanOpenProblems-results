import Submission.GPY.EulerAtZero

/-!
# A uniform quadratic remainder for binomial Euler factors

This elementary analytic/algebraic lemma expands `(1-z)^k` through its
linear term with an explicit polynomial remainder bounded on the unit disk.
It is intended for estimating the normalized two-variable Euler products
arising in the GPY local-divisor calculation.  It does not supply their
truncated-divisor asymptotics.
-/

open Complex

namespace GPY.PowerRemainder

/-- The polynomial remaining after the constant and linear terms in
`(1-z)^k` are removed. -/
noncomputable def remainder : ℕ → ℂ → ℂ
  | 0, _ => 0
  | k + 1, z => (1 - z) * remainder k z + (k : ℂ)

/-- A simple explicit upper bound for the polynomial on the unit disk. -/
noncomputable def bound : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * bound k + (k : ℝ)

theorem bound_nonneg (k : ℕ) : 0 ≤ bound k := by
  induction k with
  | zero => simp [bound]
  | succ k ih => simp only [bound]; positivity

/-- Exact division-free binomial expansion to second order. -/
theorem one_sub_pow (k : ℕ) (z : ℂ) :
    (1 - z) ^ k = 1 - (k : ℂ) * z + z ^ 2 * remainder k z := by
  induction k with
  | zero => simp [remainder]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [remainder, Nat.cast_succ]
    ring

/-- The polynomial remainder has a bound depending only on `k`, uniformly
throughout the closed unit disk. -/
theorem norm_remainder_le (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖remainder k z‖ ≤ bound k := by
  induction k with
  | zero => simp [remainder, bound]
  | succ k ih =>
    have h1 : ‖(1 : ℂ) - z‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) z
      simp only [norm_one] at h
      linarith
    have hmul : ‖(1 : ℂ) - z‖ * ‖remainder k z‖ ≤ 2 * bound k :=
      mul_le_mul h1 ih (norm_nonneg _) (by norm_num)
    calc
      ‖remainder (k + 1) z‖ ≤ ‖(1 : ℂ) - z‖ * ‖remainder k z‖ + (k : ℝ) := by
        simpa only [remainder, norm_mul, Complex.norm_natCast] using
          norm_add_le ((1 - z) * remainder k z) (k : ℂ)
      _ ≤ 2 * bound k + (k : ℝ) := add_le_add_left hmul _
      _ = bound (k + 1) := rfl

/-- Quantitative second-order approximation to `(1-z)^k`. -/
theorem norm_linear_error_le (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) ^ k - (1 - (k : ℂ) * z)‖ ≤ bound k * ‖z‖ ^ 2 := by
  have heq : (1 - z) ^ k - (1 - (k : ℂ) * z) = z ^ 2 * remainder k z := by
    rw [one_sub_pow]
    ring
  rw [heq, norm_mul, norm_pow]
  nlinarith [norm_remainder_le k z hz, sq_nonneg ‖z‖]

#print axioms one_sub_pow
#print axioms norm_remainder_le
#print axioms norm_linear_error_le

end GPY.PowerRemainder
