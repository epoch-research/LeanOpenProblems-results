import Submission.GPY.SmoothCritical
import Submission.GPY.MixedHighSmoothLocal

/-!
# Finite high-degree polynomial representation of the smoothed model

The approximating derivative and its primitive are represented as finite
linear combinations of normalized monomials, all beginning at degree
`ell + q`.  Thus one can choose `q` above the proved high-smoothing
threshold while preserving the positive critical beta model.
-/

open Complex Real Finset Filter Set MeasureTheory intervalIntegral Polynomial
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
namespace GPY.SmoothPolynomial
open GPY.SmoothApproximation GPY.SmoothCritical GPY.HighSmoothTail

/-- The geometric-polynomial factor after the explicit high power of `y`
has been removed. -/
noncomputable def smoothRemainder (ell q N : ℕ) : Polynomial ℝ :=
  Polynomial.C ((ell.factorial : ℝ)⁻¹) *
    (∑ i ∈ Finset.range N, (1 - Polynomial.X) ^ i) ^ q

/-- The residual degree of the `j`th normalized monomial. -/
def smoothDegree (ell q j : ℕ) : ℕ := ell + q + j

/-- Coefficients in the factorial-normalized monomial basis. -/
noncomputable def smoothCoefficient (ell q N j : ℕ) : ℝ :=
  (smoothRemainder ell q N).coeff j * ((smoothDegree ell q j).factorial : ℝ)

/-- The normalized monomial basis and its primitive. -/
noncomputable def normalizedPower (m : ℕ) (y : ℝ) : ℝ := y ^ m / (m.factorial : ℝ)
noncomputable def normalizedPrimitivePower (m : ℕ) (y : ℝ) : ℝ :=
  y ^ (m + 1) / ((m + 1).factorial : ℝ)

/-- Finite geometric factorization, valid even at the endpoints. -/
theorem geometric_factor (N : ℕ) (y : ℝ) :
    y * (∑ i ∈ Finset.range N, (1 - y) ^ i) = 1 - (1 - y) ^ N := by
  calc
    _ = -((∑ i ∈ Finset.range N, (1 - y) ^ i) * ((1 - y) - 1)) := by ring
    _ = _ := by rw [geom_sum_mul]; ring

/-- The smoothed derivative is a high power times a finite polynomial. -/
theorem smoothDerivative_eq_polynomial (ell q N : ℕ) (y : ℝ) :
    smoothDerivative ell q N y = y ^ (ell + q) * (smoothRemainder ell q N).eval y := by
  have heval : (smoothRemainder ell q N).eval y =
      (ell.factorial : ℝ)⁻¹ * (∑ i ∈ Finset.range N, (1 - y) ^ i) ^ q := by
    simp only [smoothRemainder, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_finset_sum, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X]
  rw [heval, pow_add]
  unfold smoothDerivative baseDerivative
  rw [← geometric_factor N y, mul_pow]
  ring

/-- Explicit finite high-degree expansion in the normalized basis. -/
theorem smoothDerivative_eq_sum (ell q N : ℕ) (y : ℝ) :
    smoothDerivative ell q N y =
      ∑ j ∈ (smoothRemainder ell q N).support,
        smoothCoefficient ell q N j * normalizedPower (smoothDegree ell q j) y := by
  rw [smoothDerivative_eq_polynomial]
  have heval : (smoothRemainder ell q N).eval y =
      ∑ j ∈ (smoothRemainder ell q N).support, (smoothRemainder ell q N).coeff j * y ^ j := by
    simpa only [Polynomial.sum] using (Polynomial.eval_eq_sum (p := smoothRemainder ell q N) (x := y))
  rw [heval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hf : ((smoothDegree ell q j).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  unfold smoothCoefficient normalizedPower smoothDegree
  rw [pow_add]
  field_simp
  <;> ring

/-- The primitive has the corresponding finite expansion with one extra
degree in each monomial. -/
theorem smoothPrimitive_eq_sum (ell q N : ℕ) (y : ℝ) :
    smoothPrimitive ell q N y =
      ∑ j ∈ (smoothRemainder ell q N).support,
        smoothCoefficient ell q N j * normalizedPrimitivePower (smoothDegree ell q j) y := by
  unfold smoothPrimitive
  simp_rw [smoothDerivative_eq_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul]
    have heq : (fun t : ℝ => normalizedPower (smoothDegree ell q j) t) =
        baseDerivative (smoothDegree ell q j) := rfl
    rw [heq, integral_baseDerivative]
    rfl
  · intro j hj
    have hc : Continuous (fun t : ℝ =>
        smoothCoefficient ell q N j * normalizedPower (smoothDegree ell q j) t) := by
      unfold normalizedPower
      fun_prop
    exact hc.intervalIntegrable 0 y

/-- Every degree in the expansion exceeds the prescribed vanishing order. -/
theorem smoothDegree_ge (ell q j : ℕ) : q ≤ smoothDegree ell q j := by
  unfold smoothDegree
  omega

#print axioms geometric_factor
#print axioms smoothDerivative_eq_polynomial
#print axioms smoothDerivative_eq_sum
#print axioms smoothPrimitive_eq_sum
#print axioms smoothDegree_ge
end GPY.SmoothPolynomial
