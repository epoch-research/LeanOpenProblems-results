import Submission.Erdos975SharpUpper975

/-!
# Regression checks for the sharp Erdős 975 upper bound

These check the requested theorem's exact type, the contribution of the input
zero, fractional real cutoffs, and an irreducible polynomial whose values are
not eventually positive.  The absolute-value sum is checked separately from
the specification's truncated sum.
-/

open Polynomial Finset Filter
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975SharpUpperRegression975

open Erdos975SharpUpper975

/-- The bound has exactly the requested quantifiers, without a sign premise. -/
theorem exact_requested_type :
    ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f →
      ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
        Erdos975.Erdos975Sum f x ≤ A * x * Real.log x :=
  erdos975_sharp_upper

/-- The natural floor is zero below one, but the sum still includes input 0. -/
theorem spec_sum_below_one (f : ℤ[X]) (x : ℝ) (hx : x < 1) :
    Erdos975.Erdos975Sum f x = (σ 0 ⌊f.eval (0 : ℤ)⌋₊ : ℝ) := by
  rw [spec_sum_eq_zero_add_positive, (Nat.floor_eq_zero).mpr hx]
  simp

/-- A negative cutoff does not silently discard the nonzero term at zero. -/
theorem zero_input_nonzero :
    Erdos975.Erdos975Sum (X + 1 : ℤ[X]) (-1 / 2 : ℝ) = 1 := by
  rw [spec_sum_below_one _ _ (by norm_num)]
  norm_num [Nat.floor_int, ArithmeticFunction.sigma_zero_apply]

/-- A nonintegral real endpoint uses the natural floor exactly. -/
theorem fractional_cutoff (f : ℤ[X]) :
    Erdos975.Erdos975Sum f (3 / 2 : ℝ) = Erdos975.Erdos975Sum f (1 : ℝ) := by
  unfold Erdos975.Erdos975Sum
  have h : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by norm_num
  simp [h]

/-- At this fractional cutoff the terms at 0 and 1 sum to 1 + 2. -/
theorem fractional_sum :
    Erdos975.Erdos975Sum (X + 1 : ℤ[X]) (3 / 2 : ℝ) = 3 := by
  rw [spec_sum_eq_zero_add_positive]
  norm_num [Nat.floor_int, ArithmeticFunction.sigma_zero_apply,
    Finset.sum_Ioc_succ_top, Nat.prime_two.divisors]

/-- A negative-valued polynomial is truncated, not replaced by its modulus. -/
theorem neg_X_spec_sum_zero (x : ℝ) :
    Erdos975.Erdos975Sum (-X : ℤ[X]) x = 0 := by
  simp [Erdos975.Erdos975Sum, Nat.floor_int]

/-- The upper bound nevertheless applies to this nonconstant irreducible
polynomial, which is not eventually positive. -/
theorem neg_X_upper :
    ∃ A > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      Erdos975.Erdos975Sum (-X : ℤ[X]) x ≤ A * x * Real.log x := by
  apply erdos975_sharp_upper (-X : ℤ[X]) (by simp)
  exact Associated.irreducible ⟨-1, mul_neg_one X⟩ Polynomial.irreducible_X

/-- In the conventional absolute-value sum, `-X` contributes as `X`. -/
theorem neg_X_abs_sum (x : ℝ) :
    (∑ n ≤ ⌊x⌋₊, (σ 0 ((-X : ℤ[X]).eval (n : ℤ)).natAbs : ℝ)) =
      Erdos975.Erdos975Sum (X : ℤ[X]) x := by
  rw [abs_sum_eq_spec_add_neg]
  simp [Erdos975.Erdos975Sum, Nat.floor_int]

#print axioms exact_requested_type
#print axioms spec_sum_below_one
#print axioms zero_input_nonzero
#print axioms fractional_cutoff
#print axioms fractional_sum
#print axioms neg_X_spec_sum_zero
#print axioms neg_X_upper
#print axioms neg_X_abs_sum

end Erdos975SharpUpperRegression975
