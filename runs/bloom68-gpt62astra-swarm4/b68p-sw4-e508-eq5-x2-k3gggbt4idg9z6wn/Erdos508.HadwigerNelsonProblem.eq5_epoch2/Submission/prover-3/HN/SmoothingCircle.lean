import Submission.HN.Circle

/-! # Fourier rule for circular averaging of Borel functions

Working with probability measure on the angle interval keeps the normalization
in Fubini's theorem the same as in `Real.circleAverage`.
-/

namespace HN.Smoothing
open MeasureTheory Real FourierTransform Set
open scoped FourierTransform ENNReal RealInnerProductSpace

noncomputable def angleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * π)⁻¹) • volume.restrict (Ioc 0 (2 * π))

instance : IsProbabilityMeasure angleMeasure := by
  constructor
  rw [angleMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, volume_Ioc,
    sub_zero, ENNReal.ofReal_inv_of_pos two_pi_pos, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_ne_zero_iff.mpr two_pi_pos) ENNReal.ofReal_ne_top]

lemma circ_eq_angle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (R : ℝ) (x : Plane) :
    circ f R x = ∫ t, f (x + circleMap 0 R t) ∂angleMeasure := by
  rw [circ, circleAverage, intervalIntegral.integral_of_le two_pi_pos.le, angleMeasure,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr two_pi_pos.le)]
  simp [circleMap]

lemma measurable_circ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : Plane → E} (hf : Measurable f) (R : ℝ) : Measurable (circ f R) := by
  simp_rw [funext (circ_eq_angle f R)]
  have h : Measurable (fun p : Plane × ℝ ↦ f (p.1 + circleMap 0 R p.2)) := by fun_prop [circleMap]
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private lemma integrable_shift_angle {f : Plane → ℂ} (hm : Measurable f) (hf : Integrable f)
    (R : ℝ) : Integrable (fun p : Plane × ℝ ↦ f (p.1 + circleMap 0 R p.2))
      (volume.prod angleMeasure) := by
  have h : Measurable (fun p : Plane × ℝ ↦ f (p.1 + circleMap 0 R p.2)) := by fun_prop [circleMap]
  apply (integrable_prod_iff' h.aestronglyMeasurable).mpr
  constructor
  · exact .of_forall fun θ ↦ (measurePreserving_add_right volume (circleMap 0 R θ)).integrable_comp_of_integrable hf
  · simpa only [integral_add_right_eq_self (fun x ↦ ‖f x‖)] using
      (integrable_const (μ := angleMeasure) (∫ x, ‖f x‖))

lemma integrable_circ {f : Plane → ℂ} (hm : Measurable f) (hf : Integrable f) (R : ℝ) :
    Integrable (circ f R) := by
  rw [funext (circ_eq_angle f R)]
  exact (integrable_shift_angle hm hf R).integral_prod_left

lemma norm_circ_le_one {f : Plane → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (R : ℝ) (x : Plane) :
    ‖circ f R x‖ ≤ 1 := by
  rw [circ_eq_angle]
  simpa using norm_integral_le_of_norm_le_const (μ := angleMeasure)
    (f := fun θ ↦ f (x + circleMap 0 R θ)) (.of_forall fun t ↦ hf _)

/-- The Fourier convention takes `x ↦ f(x+t)` to multiplication by the positive character. -/
lemma fourier_shift (f : Plane → ℂ) (t ξ : Plane) :
    𝓕 (fun x ↦ f (x + t)) ξ = (𝐞 (inner ℝ t ξ) : ℂ) * 𝓕 f ξ :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right fourierChar volume (innerₗ Plane) f t) ξ

/-- Fourier transform of normalized circular averaging, as an everywhere pointwise identity. -/
theorem fourier_circ {f : Plane → ℂ} (hm : Measurable f) (hf : Integrable f) (R : ℝ) (ξ : Plane) :
    𝓕 (circ f R) ξ = circleSymbol R ξ * 𝓕 f ξ := by
  let χ : Plane → ℂ := fun x ↦ 𝐞 (-inner ℝ x ξ)
  have hc : Measurable χ := by dsimp [χ]; fun_prop [fourierChar_apply]
  let F := fun (x : Plane) (θ : ℝ) ↦ χ x * f (x + circleMap 0 R θ)
  have hF : Measurable (Function.uncurry F) := by dsimp [F, Function.uncurry]; fun_prop [circleMap]
  have hi : Integrable (Function.uncurry F) (volume.prod angleMeasure) := by
    apply (integrable_shift_angle hm hf R).mono hF.aestronglyMeasurable
    exact .of_forall fun p ↦ by simp only [F, χ, Function.uncurry, norm_mul, Circle.norm_coe, one_mul, le_rfl]
  calc
    _ = ∫ x, ∫ θ, F x θ ∂angleMeasure := by
      simp only [Real.fourier_eq, circ_eq_angle, F, χ, Circle.smul_def, smul_eq_mul,
        integral_const_mul]
    _ = ∫ θ, (∫ x : Plane, F x θ) ∂angleMeasure := integral_integral_swap hi
    _ = ∫ θ, (𝐞 (inner ℝ (circleMap 0 R θ) ξ) : ℂ) * 𝓕 f ξ ∂angleMeasure := by
      congr 1 with θ
      exact fourier_shift f _ _
    _ = _ := by simp [integral_mul_const, circleSymbol, circ_eq_angle, fourierChar_apply]

end HN.Smoothing
