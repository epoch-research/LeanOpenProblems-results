import Submission.Maynard.VariationalStep
import Submission.Maynard.Concentration

/-!
# Concentration for the explicit seven-step profile

Normalize `g(t)^2 dt` to a probability measure.  Its support is contained
in `[0,127/5]`, and its mean is exactly `109/127`.  Chebyshev on 9,999
independent copies shows that their sum is at most `10000-127/5` with
probability at least `17/20`.  The resulting elementary score is strictly
larger than four.  The final identification with the simplex integrals in
Maynard's `M_k` is a separate task and is not claimed here.
-/

open Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.ProfileMeasure

open Maynard.VariationalStep Maynard.Concentration

/-- The normalized squared-profile density. -/
noncomputable def density (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((320 / 127 : ℝ) * g t ^ 2)

noncomputable def law : Measure ℝ := volume.withDensity density

theorem measurable_g : Measurable g := by
  unfold g
  apply Finset.measurable_sum
  intro j hj
  exact measurable_const.indicator (show MeasurableSet (block j) from measurableSet_Ioc)

theorem measurable_density : Measurable density := by
  unfold density
  exact (measurable_const.mul (measurable_g.pow_const 2)).ennreal_ofReal

theorem density_nonneg (t : ℝ) : 0 ≤ (320 / 127 : ℝ) * g t ^ 2 := by positivity

theorem integral_normalizing_density :
    (∫ t : ℝ, (320 / 127 : ℝ) * g t ^ 2) = 1 := by
  rw [integral_const_mul, integral_g_sq]
  norm_num

/-- The normalized squared profile really is a probability measure. -/
instance law_probability : IsProbabilityMeasure law := by
  apply isProbabilityMeasure_iff.mpr
  unfold law
  rw [withDensity_apply density MeasurableSet.univ, Measure.restrict_univ]
  unfold density
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_g_sq.const_mul (320 / 127 : ℝ))
    (Filter.Eventually.of_forall density_nonneg)]
  rw [integral_normalizing_density]
  norm_num

/-- Every point in the support is within the fixed bounded interval. -/
theorem law_bounded : ∀ᵐ t ∂law, t ∈ Set.Icc (0 : ℝ) (127 / 5) := by
  unfold law
  apply (ae_withDensity_iff measurable_density).2
  filter_upwards [] with t ht
  by_contra hnot
  have hout : t ∉ Set.Ioc (0 : ℝ) (127 / 5) := by
    intro hx
    exact hnot ⟨hx.1.le, hx.2⟩
  have hg := g_zero_of_not_mem t hout
  apply ht
  simp [density, hg]

/-- The mean of the normalized squared profile is `109/127`. -/
theorem law_mean : (∫ t : ℝ, t ∂law) = 109 / 127 := by
  unfold law
  have he := integral_withDensity_eq_integral_toReal_smul (μ := (volume : Measure ℝ))
    measurable_density (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun t : ℝ => t)
  rw [he]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 * t) =
      fun t => (320 / 127 : ℝ) * (t * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_t_mul_g_sq]
  norm_num

/-- The explicit independent-product concentration estimate. -/
theorem profile_good_probability :
    (17 / 20 : ℝ) ≤
      (Measure.pi (fun _ : Fin 9999 => law)).real
        {x : Fin 9999 → ℝ | (∑ i, x i) ≤ (10000 : ℝ) - 127 / 5} := by
  have h := product_good_probability law (fun t : ℝ => t) measurable_id
    (127 / 5) (109 / 127) (10000 - 127 / 5)
    (by norm_num) (by norm_num) (by norm_num) law_mean law_bounded 9999 (by norm_num)
  have hnum : (17 / 20 : ℝ) ≤
      1 - (9999 : ℝ) * (127 / 5) /
        ((10000 : ℝ) - 127 / 5 - (9999 : ℝ) * (109 / 127)) ^ 2 := by
    norm_num
  exact hnum.trans h

/-- The concentration factor and the exact one-dimensional score leave a
strict margin above four. -/
theorem profile_score_margin :
    (4 : ℝ) < (3136 / 635) * (17 / 20) := by norm_num

#print axioms law_probability
#print axioms law_bounded
#print axioms law_mean
#print axioms profile_good_probability
#print axioms profile_score_margin

end Maynard.ProfileMeasure
