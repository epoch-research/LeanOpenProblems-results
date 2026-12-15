import Submission.GPY.VaughanIdentity

/-!
# Elementary bounds for Vaughan coefficients

The short Type-I convolution is bounded pointwise by `log n` using the exact
von Mangoldt divisor identity.  The long Möbius coefficient is bounded by
the number of divisors.  No prime-distribution input is used.
-/

open Finset
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

set_option maxHeartbeats 1000000

namespace GPY.VaughanCoefficients

open GPY.VaughanIdentity

/-- The absolute value of the truncated Möbius function is at most one. -/
theorem abs_cutoff_moebius_le_one (V n : ℕ) :
    |cutoff V (μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [cutoff_apply]
  by_cases h : n ≤ V
  · rw [if_pos h]
    change |(μ n : ℝ)| ≤ 1
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  · simp [h]

/-- The truncated von Mangoldt coefficient is nonnegative and no larger than
`Λ(n)`. -/
theorem term1_bounds (U n : ℕ) : 0 ≤ term1 U n ∧ term1 U n ≤ Λ n := by
  unfold term1
  rw [cutoff_apply]
  by_cases h : n ≤ U <;> simp [h, ArithmeticFunction.vonMangoldt_nonneg]

/-- Exact divisor expression for Vaughan's short Type-I coefficient. -/
theorem shortCoefficient_apply (U V n : ℕ) :
    shortCoefficient U V n = ∑ d ∈ n.divisors,
      term1 U d * cutoff V (μ : ArithmeticFunction ℝ) (n / d) := by
  rw [shortCoefficient, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d e => term1 U d * cutoff V (μ : ArithmeticFunction ℝ) e)]

/-- The short coefficient is bounded pointwise by `log n`, uniformly in
both truncation parameters. -/
theorem abs_shortCoefficient_le_log (U V n : ℕ) :
    |shortCoefficient U V n| ≤ Real.log (n : ℝ) := by
  rw [shortCoefficient_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors, |term1 U d * cutoff V (μ : ArithmeticFunction ℝ) (n / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ n.divisors, Λ d := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, abs_of_nonneg (term1_bounds U d).1]
      have hmu := abs_cutoff_moebius_le_one V (n / d)
      have hterm := term1_bounds U d
      nlinarith
    _ = Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_sum

/-- The partial Möbius coefficient is bounded by the full divisor count. -/
theorem abs_mobiusDivisorSum_le_card (V n : ℕ) :
    |mobiusDivisorSum V n| ≤ (n.divisors.card : ℝ) := by
  rw [mobiusDivisorSum_apply]
  calc
    _ ≤ ∑ d ∈ n.divisors, |if d ≤ V then (μ d : ℝ) else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases h : d ≤ V
      · simp only [if_pos h]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
      · simp [h]
    _ = _ := by simp

#print axioms abs_cutoff_moebius_le_one
#print axioms term1_bounds
#print axioms shortCoefficient_apply
#print axioms abs_shortCoefficient_le_log
#print axioms abs_mobiusDivisorSum_le_card

end GPY.VaughanCoefficients
