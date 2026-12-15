import Submission.Maynard.ProfileMeasure

/-!
# Exact variance of the explicit Maynard profile

The variance of the normalized squared seven-step profile is evaluated
exactly.  This gives a much sharper concentration estimate than bounding
the variance by the full support length.
-/

open Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace Maynard.ProfileVariance

open Maynard.VariationalStep Maynard.ProfileMeasure

/-- The quadratic moment of one constant interval piece. -/
theorem integral_block_quadratic (j : Fin 7) (c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => t ^ 2 * c) t) =
      ((upper j) ^ 3 - (lower j) ^ 3) / 3 * c := by
  rw [integral_indicator (show MeasurableSet (block j) from measurableSet_Ioc)]
  change (∫ t in Set.Ioc (lower j) (upper j), t ^ 2 * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const, integral_pow]
  norm_num

/-- Exact unnormalized second moment of the squared profile. -/
theorem integral_t_sq_mul_g_sq :
    (∫ t : ℝ, t ^ 2 * g t ^ 2) = 10649 / 4800 := by
  have heq (t : ℝ) : t ^ 2 * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator (fun x => x ^ 2 * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_quadratic]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact ((continuous_id.pow 2).mul continuous_const).integrableOn_Ioc

theorem law_memLp : MemLp (fun t : ℝ => t) 2 law :=
  memLp_of_bounded law_bounded measurable_id.aestronglyMeasurable 2

/-- Exact second moment under the normalized probability law. -/
theorem law_second_moment : (∫ t : ℝ, t ^ 2 ∂law) = 10649 / 1905 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 * t ^ 2) =
      fun t => (320 / 127 : ℝ) * (t ^ 2 * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_t_sq_mul_g_sq]
  norm_num

/-- Exact variance, substantially smaller than the support-length bound
`127/5` used in the first witness. -/
theorem law_variance :
    variance (fun t : ℝ => t) law = 1174208 / 241935 := by
  rw [variance_eq_sub law_memLp]
  change (∫ t : ℝ, t ^ 2 ∂law) - (∫ t : ℝ, t ∂law) ^ 2 = _
  rw [law_second_moment, law_mean]
  norm_num

#print axioms integral_t_sq_mul_g_sq
#print axioms law_second_moment
#print axioms law_variance

end Maynard.ProfileVariance
