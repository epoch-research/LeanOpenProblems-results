import Submission.Erdos68FixedPointLarge
import Submission.Erdos68FixedPointFarey20000

/-!
# Finite results for the factorial-minus-one series

This entry point combines two independent finite exclusions.  It does not
assert irrationality or the infinitude of ceiling divisibility failures.

To rebuild only these helpers and their dependencies:
`ulimit -s 65536; lake build Submission.Erdos68FixedPointResults`.
-/

namespace Erdos68FixedPointResults

/-- Every rational value of the series has a very large denominator, and
    that denominator cannot divide `100000!`. -/
theorem denominator_conditions (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    10 ^ 38668 < q.den ∧ ¬ q.den ∣ (100000 : ℕ).factorial := by
  have hs : Erdos68Window.series = (q : ℝ) := by
    change (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (q : ℝ)
    exact hq.symm
  exact ⟨Erdos68FixedPointFarey20000.rational_denominator_gt_pow38668_explicit q hq,
    Erdos68FixedPoint.denominator_not_dvd_factorial_100000 q hs⟩

/-- A rational with denominator dividing `100000!` cannot equal the series. -/
theorem ne_series_of_denominator_dvd_factorial (q : ℚ)
    (hden : q.den ∣ (100000 : ℕ).factorial) :
    (q : ℝ) ≠ ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ) := by
  intro hq
  exact (denominator_conditions q hq).2 hden

/-- The exact finite obstruction used for the factorial-family exclusion. -/
theorem ceiling_remainder :
    Erdos68Carry.C 100001 % (100001 : ℤ) = 72894 :=
  Erdos68FixedPoint.C_100001_mod

/-- The single excluded denominator `100000!` lies beyond the uniform bound. -/
theorem excluded_denominator_gt_uniform_bound :
    10 ^ 38668 < (100000 : ℕ).factorial :=
  Erdos68FixedPoint.factorial_100000_gt_pow38668

#print axioms denominator_conditions
#print axioms ne_series_of_denominator_dvd_factorial
#print axioms ceiling_remainder
#print axioms excluded_denominator_gt_uniform_bound

end Erdos68FixedPointResults
