import Submission.Maynard.ThirdProfile

/-!
# Fifth and sixth central moments of the seven-step profile

The profile law is compactly supported and has an explicitly piecewise
constant density.  These are exact rational interval-integral evaluations,
used for a sharper one-sided concentration estimate.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.HigherProfile

open Maynard.VariationalStep Maynard.ProfileMeasure

/-- Fifth central moment over one constant profile block. -/
theorem integral_block_centered_fifth (j : Fin 7) (u c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => (t - u) ^ 5 * c) t) =
      (((upper j - u) ^ 6 - (lower j - u) ^ 6) / 6) * c := by
  rw [integral_indicator (show MeasurableSet (block j) from measurableSet_Ioc)]
  change (∫ t in Set.Ioc (lower j) (upper j), (t - u) ^ 5 * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 5) u, integral_pow]
  norm_num

/-- Sixth central moment over one constant profile block. -/
theorem integral_block_centered_sixth (j : Fin 7) (u c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => (t - u) ^ 6 * c) t) =
      (((upper j - u) ^ 7 - (lower j - u) ^ 7) / 7) * c := by
  rw [integral_indicator (show MeasurableSet (block j) from measurableSet_Ioc)]
  change (∫ t in Set.Ioc (lower j) (upper j), (t - u) ^ 6 * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 6) u, integral_pow]
  norm_num

/-- Exact unnormalized fifth central moment of `g²`. -/
theorem integral_centered_fifth_mul_g_sq :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 5 * g t ^ 2) =
      14993669070489249 / 1625904006250 := by
  have heq (t : ℝ) : (t - (109 / 127 : ℝ)) ^ 5 * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator
        (fun x => (x - (109 / 127 : ℝ)) ^ 5 * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_centered_fifth]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact (((continuous_id.sub continuous_const).pow 5).mul continuous_const).integrableOn_Ioc

/-- Exact unnormalized sixth central moment of `g²`. -/
theorem integral_centered_sixth_mul_g_sq :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 6 * g t ^ 2) =
      687618313944080409677 / 3613571653890625 := by
  have heq (t : ℝ) : (t - (109 / 127 : ℝ)) ^ 6 * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator
        (fun x => (x - (109 / 127 : ℝ)) ^ 6 * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_centered_sixth]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact (((continuous_id.sub continuous_const).pow 6).mul continuous_const).integrableOn_Ioc

/-- Exact fifth central moment under the normalized profile law. -/
theorem law_centered_fifth :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 5 ∂law) =
      479797410255655968 / 20648980879375 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 *
      (t - (109 / 127 : ℝ)) ^ 5) =
      fun t => (320 / 127 : ℝ) * ((t - (109 / 127 : ℝ)) ^ 5 * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_centered_fifth_mul_g_sq]
  norm_num

/-- Exact sixth central moment under the normalized profile law. -/
theorem law_centered_sixth :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 6 ∂law) =
      44007572092421146219328 / 91784720008821875 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 *
      (t - (109 / 127 : ℝ)) ^ 6) =
      fun t => (320 / 127 : ℝ) * ((t - (109 / 127 : ℝ)) ^ 6 * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_centered_sixth_mul_g_sq]
  norm_num

#print axioms integral_centered_fifth_mul_g_sq
#print axioms integral_centered_sixth_mul_g_sq
#print axioms law_centered_fifth
#print axioms law_centered_sixth

end Maynard.HigherProfile
