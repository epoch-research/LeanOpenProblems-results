import Submission.Maynard.FourthProfile

/-!
# Third central moment of the seven-step profile

A finite exact interval calculation evaluates the third central moment of
the squared-profile probability law.  This permits a shifted fourth-moment
one-sided concentration bound.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ThirdProfile

open Maynard.VariationalStep Maynard.ProfileMeasure

/-- Third central moment over one constant profile block. -/
theorem integral_block_centered_third (j : Fin 7) (u c : ℝ) :
    (∫ t : ℝ, (block j).indicator (fun t => (t - u) ^ 3 * c) t) =
      (((upper j - u) ^ 4 - (lower j - u) ^ 4) / 4) * c := by
  rw [integral_indicator (show MeasurableSet (block j) from measurableSet_Ioc)]
  change (∫ t in Set.Ioc (lower j) (upper j), (t - u) ^ 3 * c) = _
  rw [← intervalIntegral.integral_of_le (lower_le_upper j),
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 3) u, integral_pow]
  norm_num

/-- Exact unnormalized third central moment of `g²`. -/
theorem integral_centered_third_mul_g_sq :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 3 * g t ^ 2) =
      1055656827 / 40322500 := by
  have heq (t : ℝ) : (t - (109 / 127 : ℝ)) ^ 3 * g t ^ 2 =
      ∑ j : Fin 7, (block j).indicator
        (fun x => (x - (109 / 127 : ℝ)) ^ 3 * (amplitude j) ^ 2) t := by
    rw [g_sq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases ht : t ∈ block j <;> simp [ht]
  simp_rw [heq]
  rw [integral_finsetSum Finset.univ]
  · simp_rw [integral_block_centered_third]
    norm_num [Fin.sum_univ_succ, lower, upper, amplitude, Real.rpow_neg, Real.rpow_natCast]
  · intro j hj
    apply (integrable_indicator_iff (s := block j) measurableSet_Ioc).2
    exact (((continuous_id.sub continuous_const).pow 3).mul continuous_const).integrableOn_Ioc

/-- The exact third central moment under the normalized profile law. -/
theorem law_centered_third :
    (∫ t : ℝ, (t - (109 / 127 : ℝ)) ^ 3 ∂law) =
      16890509232 / 256047875 := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul measurable_density
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [density, ENNReal.toReal_ofReal (density_nonneg _), smul_eq_mul]
  have heq : (fun t : ℝ => (320 / 127 : ℝ) * g t ^ 2 *
      (t - (109 / 127 : ℝ)) ^ 3) =
      fun t => (320 / 127 : ℝ) * ((t - (109 / 127 : ℝ)) ^ 3 * g t ^ 2) := by
    funext t
    ring
  rw [heq, integral_const_mul, integral_centered_third_mul_g_sq]
  norm_num

#print axioms integral_centered_third_mul_g_sq
#print axioms law_centered_third

end Maynard.ThirdProfile
