import Submission.Maynard.ProfileVariance

/-!
# Fourth central moment of the seven-step profile

We evaluate the fourth central moment of the probability law whose density
is proportional to the square of the existing seven-step Maynard profile.
The calculation is a finite sum of exact interval integrals.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.FourthProfile

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProfileVariance

/-- Fourth central moment over one constant profile block. -/
theorem integral_block_centered_fourth (j : Fin 7) (u c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => (t - u) ^ 4 * c) t) =
      (((upper j - u) ^ 5 - (lower j - u) ^ 5) / 5) * c := by
  rw [integral_indicator (show MeasurableSet (block j) from measurableSet_Ioc)]
  change (∫ t in Set.Ioc (lower j) (upper j), (t - u) ^ 4 * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 4) u, integral_pow]
  norm_num

/-- Exact unnormalized central fourth moment of `g²`. -/
theorem integral_centered_fourth_mul_g_sq :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 4 * g t ^ 2) =
      15046918047049 / 32005984375 := by
  have heq (t : ℝ) : (t - (109 / 127 : ℝ)) ^ 4 * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator
        (fun x => (x - (109 / 127 : ℝ)) ^ 4 * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_centered_fourth]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact (((continuous_id.sub continuous_const).pow 4).mul continuous_const).integrableOn_Ioc

/-- The centered coordinate is essentially bounded under the profile law. -/
theorem centered_memLp_top :
    MemLp (fun t : ℝ => t - (109 / 127 : ℝ)) ∞ law := by
  have hid : MemLp (fun t : ℝ => t) ∞ law :=
    memLp_of_bounded law_bounded measurable_id.aestronglyMeasurable ∞
  exact hid.sub (memLp_const _)

theorem law_centered_mean :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ∂law) = 0 := by
  rw [integral_sub (law_memLp.integrable (by norm_num)) (integrable_const _), law_mean]
  simp

/-- Exact central second moment. -/
theorem law_centered_second :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 2 ∂law) = 1174208 / 241935 := by
  have h := law_variance
  rw [variance_eq_integral (X := fun t : ℝ => t) (μ := law)
    measurable_id.aemeasurable, law_mean] at h
  exact h

/-- Exact central fourth moment. -/
theorem law_centered_fourth :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 4 ∂law) =
      963002755011136 / 812952003125 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 *
      (t - (109 / 127 : ℝ)) ^ 4) =
      fun t => (320 / 127 : ℝ) * ((t - (109 / 127 : ℝ)) ^ 4 * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_centered_fourth_mul_g_sq]
  norm_num

#print axioms integral_block_centered_fourth
#print axioms integral_centered_fourth_mul_g_sq
#print axioms law_centered_second
#print axioms law_centered_fourth

end Maynard.FourthProfile
