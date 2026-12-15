import Mathlib

/-!
# Elementary certificates for a product-sieve calculation

This file checks only the pointwise minorant inequality, exact rational
constants, and one finite factorization/square-inequality example.  It does
not formalize the analytic distribution estimates or prove Erdős 972.  It
has no dependency on `Submission.Spec`.
-/

namespace Erdos972.ProductSieveAlgebra

/-- A product minorant formed from one-variable lower and upper bounds.
The lower bounds may be negative, so their product alone is not a minorant. -/
theorem product_minorant {A B L₁ L₂ U₁ U₂ : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL₁ : L₁ ≤ A) (hL₂ : L₂ ≤ B)
    (hU₁ : A ≤ U₁) (hU₂ : B ≤ U₂) :
    L₁ * U₂ + U₁ * L₂ - U₁ * U₂ ≤ A * B := by
  have hU₁₀ : 0 ≤ U₁ := le_trans hA hU₁
  have hU₂₀ : 0 ≤ U₂ := le_trans hB hU₂
  have h₁ : 0 ≤ (A - L₁) * U₂ := mul_nonneg (sub_nonneg.mpr hL₁) hU₂₀
  have h₂ : 0 ≤ U₁ * (B - L₂) := mul_nonneg hU₁₀ (sub_nonneg.mpr hL₂)
  have h₃ : 0 ≤ (U₁ - A) * (U₂ - B) :=
    mul_nonneg (sub_nonneg.mpr hU₁) (sub_nonneg.mpr hU₂)
  nlinarith

/-- The exact slack in the fully rational part of the P5/P5 sieve bound. -/
theorem composite_pair_constant :
    (2 : ℝ) < (28 / 3) * (2 * (22853 / 3933) - 47 / 5 - 2) := by
  norm_num

/-- The rational part of the sharper full-product composite P4/P4 bound. -/
theorem composite_p4_pair_constant :
    let L₀ : ℝ := 18486 / 4685
    let U₀ : ℝ := 28 / 5
    let U₁ : ℝ := 113 / 20
    let Uₚ : ℝ := 123 / 20
    0 < 2 * L₀ - U₁ ∧
      (1 : ℝ) / 4 < U₀ * (2 * L₀ - U₁) - 2 * Uₚ := by
  norm_num

/-- The exact rational slack in the hybrid prime--P3 sieve bound. -/
theorem prime_p3_constant :
    (1 : ℝ) / 4 < 28/3 - (593/50 + 13/4) / (4997/3000) := by
  norm_num

/-- Exponent and constant gaps for the distinct growing-factor obstruction. -/
theorem growing_factor_constant_checks :
    let θ' : ℝ := 9799 / 10000
    let u : ℝ := 3 / 50
    θ' - (1-u) = 399/10000 ∧ 2/(θ'-(1-u)) < 52 ∧
      (52 : ℝ)/500 < 1/8 ∧ (52 : ℝ)/250 < 1/4 := by
  norm_num

/-- Rational polynomial-integral bounds used for the linear sieve constants.
The separate argument relating these fractions to logarithmic integrals is not
formalized here. -/
theorem sieve_fraction_bounds :
    ((2 * (15757912 / 22733865) + 222863 / 15482880) / 5 : ℝ) > 7/25 ∧
    ((1 + 181774721 / 1210809600) / 4 : ℝ) < 29/100 ∧
    ((1 + 181774721 / 1210809600 +
        8998121239668461 / 34747588690214400) / 5 : ℝ) < 141/500 := by
  norm_num

/-- All the rational exponent choices leave a strict distribution margin. -/
theorem exponent_margins :
    let u : ℝ := 3 / 50
    let t : ℝ := 833 / 2500
    let v : ℝ := 34 / 125
    let θ : ℝ := 1333 / 2000
    0 < u ∧ u < t - 4*u ∧ t - 4*u < t - 3*u ∧
      t - 3*u < v ∧ v + u < t ∧ 2*t < θ ∧ θ < 2/3 := by
  norm_num

/-- Scale and sieve parameter margins for the sharper P4/P4 theorem. -/
theorem full_product_parameter_checks :
    let δ : ℝ := 1 / 50
    let θ : ℝ := 49 / 50
    let ρ : ℝ := 101 / 200
    let t : ℝ := 61 / 125
    let tₚ : ℝ := 833 / 2500
    let u : ℝ := 1 / 10
    let v : ℝ := 8 / 25
    0 < δ ∧ θ = 1-δ ∧ ρ = 1/2+δ/4 ∧ 2*t < θ ∧
      1+δ/4 < 2*ρ ∧ 1/3+δ/4 < ρ ∧ ρ < 2/3 ∧ tₚ < 1/3 ∧
      0 < u ∧ u < v ∧ v < t-u ∧ 4 < t/u ∧ t/u < 5 ∧
      3 < tₚ/u ∧ tₚ/u < 4 := by
  norm_num

/-- Scale and cutoff margins in the hybrid linear--Selberg P3 sieve. -/
theorem prime_p3_parameter_checks :
    let u : ℝ := 3 / 50
    let v : ℝ := 3 / 7
    let h : ℝ := 27 / 100
    let t : ℝ := 833 / 2500
    let θ : ℝ := 49 / 50
    let θ' : ℝ := 9799 / 10000
    let lam : ℝ := 4997 / 3000
    0 < u ∧ u < h ∧ h < t-u ∧ t-u < t ∧ t < v ∧
      v < θ'-2*u ∧ θ' < θ ∧ 5 < t/u ∧ t/u < 6 ∧
      0 < lam ∧ lam < 4-1/v := by
  norm_num

/-- Parameter checks for the two one-prime Richert sieves.  The positivity
of the logarithmic main terms is checked separately using exact fractions. -/
theorem richert_parameter_checks :
    let t : ℝ := 833 / 2500
    let u₈ : ℝ := 1 / 8
    let v₈ : ℝ := 4 / 15
    let u₇ : ℝ := 1 / 7
    let v₇ : ℝ := 1 / 4
    (0 < u₈ ∧ u₈ < v₈ ∧ v₈ < t ∧ 2 < t/u₈ ∧ t/u₈ < 4 ∧
      (t-u₈)/u₈ < 3 ∧ (0 : ℝ) < 31/25 ∧ 31/25 < 5-1/v₈) ∧
    (0 < u₇ ∧ u₇ < v₇ ∧ v₇ < t ∧ 2 < t/u₇ ∧ t/u₇ < 4 ∧
      (t-u₇)/u₇ < 3 ∧ (0 : ℝ) < 999/1000 ∧ 999/1000 < 5-1/v₇) := by
  norm_num

/-- A finite, exact, two-composite arithmetic example, with the squared
inequalities certifying both the floor for `sqrt 2` and fractional-part
interval `(1/4,3/4)`.  This is not an asymptotic statement. -/
theorem finite_composite_example :
    1000007 = 29 * 34483 ∧ 1414223 = 557 * 2539 ∧
    Nat.Prime 29 ∧ Nat.Prime 34483 ∧ Nat.Prime 557 ∧ Nat.Prime 2539 ∧
    1414223 ^ 2 < 2 * 1000007 ^ 2 ∧
    2 * 1000007 ^ 2 < 1414224 ^ 2 ∧
    (4 * 1414223 + 1) ^ 2 < 32 * 1000007 ^ 2 ∧
    32 * 1000007 ^ 2 < (4 * 1414223 + 3) ^ 2 := by
  norm_num

end Erdos972.ProductSieveAlgebra

#print axioms Erdos972.ProductSieveAlgebra.product_minorant
#print axioms Erdos972.ProductSieveAlgebra.composite_pair_constant
#print axioms Erdos972.ProductSieveAlgebra.composite_p4_pair_constant
#print axioms Erdos972.ProductSieveAlgebra.prime_p3_constant
#print axioms Erdos972.ProductSieveAlgebra.growing_factor_constant_checks
#print axioms Erdos972.ProductSieveAlgebra.sieve_fraction_bounds
#print axioms Erdos972.ProductSieveAlgebra.exponent_margins
#print axioms Erdos972.ProductSieveAlgebra.full_product_parameter_checks
#print axioms Erdos972.ProductSieveAlgebra.prime_p3_parameter_checks
#print axioms Erdos972.ProductSieveAlgebra.richert_parameter_checks
#print axioms Erdos972.ProductSieveAlgebra.finite_composite_example
