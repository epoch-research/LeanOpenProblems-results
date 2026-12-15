import Submission.GPY.MellinLaplace
import Submission.GPY.BetaConstants

/-!
# Exact evaluation of the model GPY double Mellin integral

The rational kernel which arises from the zeta pole is evaluated by the
Laplace/Fubini bridge, Mellin inversion, and the beta integral.  This is an
exact model calculation, not an estimate of the actual Euler-product error.
-/

open Complex Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 5000000
namespace GPY.ModelIntegral
open GPY.EulerAbsolute GPY.VerticalKernel GPY.MellinLaplace GPY.BetaConstants

/-- The inverse-Mellin normalization. -/
noncomputable def mellinNorm : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)

/-- A cutoff polynomial appearing after both vertical inversions. -/
noncomputable def betaPolynomial (n u v : ℕ) (L x : ℝ) : ℝ :=
  x ^ n * (L - x) ^ (u + v) /
    ((n.factorial : ℝ) * (u.factorial : ℝ) * (v.factorial : ℝ))

/-- Pointwise evaluation of the normalized convolution integrand. -/
theorem normalized_convolution_eq_indicator
    (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L x : ℝ) (hc : 0 < c) :
    (mellinNorm ^ 2 * (1 / (n.factorial : ℂ))) *
      ((x : ℂ) ^ n * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t) *
        (∫ w : ℝ, kernel v c (Real.exp (x - L)) w)) =
      (Iic L).indicator (fun y => (betaPolynomial n u v L y : ℂ)) x := by
  have hr : (mellinNorm ^ 2 * (1 / (n.factorial : ℂ))) *
      ((x : ℂ) ^ n * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t) *
        (∫ w : ℝ, kernel v c (Real.exp (x - L)) w)) =
      ((x : ℂ) ^ n / (n.factorial : ℂ)) *
        (mellinNorm * (∫ t : ℝ, kernel u c (Real.exp (x - L)) t)) *
        (mellinNorm * (∫ w : ℝ, kernel v c (Real.exp (x - L)) w)) := by ring
  rw [hr]
  unfold mellinNorm
  rw [vertical_exp_integral u hu c hc L x, vertical_exp_integral v hv c hc L x]
  by_cases hx : x ≤ L
  · rw [if_pos hx, if_pos hx, Set.indicator_of_mem (show x ∈ Iic L from hx)]
    unfold betaPolynomial
    push_cast
    rw [pow_add]
    ring
  · rw [if_neg hx, if_neg hx, Set.indicator_of_notMem (show x ∉ Iic L from hx)]
    simp

/-- The positive-degree model double Mellin kernel has exactly the GPY
binomial/factorial coefficient. -/
theorem double_model_integral (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (c L : ℝ) (hc : 0 < c) (hL : 0 < L) :
    mellinNorm ^ 2 * (∫ t : ℝ, ∫ w : ℝ, modelIntegrand n u v c L t w) =
      (((Nat.choose (u + v) u : ℝ) * L ^ (u + v + n + 1) /
        ((u + v + n + 1).factorial : ℝ) : ℝ) : ℂ) := by
  rw [double_model_eq_laplace_convolution n u v hu hv c L hc]
  rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
  simp_rw [normalized_convolution_eq_indicator n u v hu hv c L _ hc]
  rw [MeasureTheory.integral_indicator measurableSet_Iic]
  rw [Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi]
  rw [← intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_ofReal]
  have hb := beta_gpy_constant (n + 1) u v (by omega) L hL
  simpa only [Nat.add_sub_cancel, betaPolynomial, Nat.add_assoc] using congrArg Complex.ofReal hb

#print axioms normalized_convolution_eq_indicator
#print axioms double_model_integral
end GPY.ModelIntegral
