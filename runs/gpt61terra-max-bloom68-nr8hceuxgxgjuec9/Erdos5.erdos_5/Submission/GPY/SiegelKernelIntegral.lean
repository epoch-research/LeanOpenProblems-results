import Submission.GPY.SiegelKernelBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Absolute inverse transform of the smoothing kernel

On a right vertical line the ninth-order kernel is absolutely integrable.
Combining this with the finite-height inverse transform gives a whole-line
integral equal to the compactly supported polynomial weight.
-/

open Complex Real Filter Finset Set MeasureTheory intervalIntegral
open scoped Topology BigOperators
set_option maxHeartbeats 10000000
namespace GPY.SiegelKernelIntegral
open GPY.SiegelSmoothing GPY.SiegelKernelInversion GPY.SiegelKernelBounds
open GPY.ArithmeticPerron

/-- The smooth kernel is continuous on a positive vertical line. -/
theorem continuous_smoothKernel_vertical (c : ℝ) (hc : 0 < c) :
    Continuous (fun t : ℝ => smoothKernel (verticalLine c t)) := by
  have hp : Continuous (fun t : ℝ => poleProduct (verticalLine c t)) := by
    unfold poleProduct
    exact continuous_finset_prod _ (fun j hj => (continuous_verticalLine c).add continuous_const)
  have hp0 (t : ℝ) : poleProduct (verticalLine c t) ≠ 0 := by
    unfold poleProduct
    apply Finset.prod_ne_zero_iff.mpr
    exact fun j hj => verticalLine_add_nat_ne_zero c hc t j
  exact hp.inv₀ hp0

/-- The full integrand is absolutely integrable on any starting line with
real part at least one. -/
theorem integrable_smooth_inverse (v c : ℝ) (hv : 0 < v) (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
      smoothKernel (verticalLine c t)) := by
  have hu : 0 < v⁻¹ := inv_pos.mpr hv
  have hcontpow : Continuous (fun t : ℝ => ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t) := by
    have hu0 : ((v⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    exact ((differentiable_id.const_cpow (Or.inl hu0)).continuous.comp (continuous_verticalLine c))
  have hcont : Continuous (fun t : ℝ => ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
      smoothKernel (verticalLine c t)) :=
    hcontpow.mul (continuous_smoothKernel_vertical c (by linarith))
  let C : ℝ := (v⁻¹) ^ c * 2 ^ (9 : ℕ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmajor : Integrable (fun t : ℝ => C * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul C
  refine hmajor.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with t
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, verticalLine_re]
  have hkernel := norm_smoothKernel_right c t hc
  have hdecay := inv_one_add_abs_pow_nine_le t
  have hp : 0 ≤ (v⁻¹) ^ c := Real.rpow_nonneg hu.le _
  calc
    _ ≤ (v⁻¹) ^ c * (2 ^ (9 : ℕ) / (1 + |t|) ^ 9) :=
      mul_le_mul_of_nonneg_left hkernel hp
    _ = C * ((1 + |t|) ^ 9)⁻¹ := by dsimp [C]; ring
    _ ≤ C * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hdecay hC

/-- The whole-line inverse transform is exactly the positive weight. -/
theorem smooth_inverse_integral (v c : ℝ) (hv : 0 < v) (hc : 1 ≤ c) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t : ℝ, ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
        smoothKernel (verticalLine c t)) = (positiveWeight v : ℂ) := by
  have hi := integrable_smooth_inverse v c hv hc
  have htend := intervalIntegral_tendsto_integral hi
    (tendsto_neg_atTop_atBot : Tendsto (fun H : ℝ => -H) atTop atBot)
    (tendsto_id : Tendsto (fun H : ℝ => H) atTop atTop)
  have hlim : Tendsto (smoothInverse v c) atTop
      (𝓝 (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, ((v⁻¹ : ℝ) : ℂ) ^ verticalLine c t *
          smoothKernel (verticalLine c t))) := by
    change Tendsto (fun H : ℝ => smoothInverse v c H) atTop _
    simpa only [smoothInverse, id_eq] using htend.const_mul (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  exact tendsto_nhds_unique hlim (tendsto_smoothInverse v c hv (by linarith))

#print axioms continuous_smoothKernel_vertical
#print axioms integrable_smooth_inverse
#print axioms smooth_inverse_integral
end GPY.SiegelKernelIntegral
