import Submission.PrimeBoundary

set_option autoImplicit false

/-! # Unsmoothing the proved Chebyshev boundary limit

Monotonicity of `ψ` and positive compactly supported smooth kernels turn the
unconditional smoothed limit from `PrimeBoundary` into `ψ(x) / x → 1`.
-/

namespace Erdos241Research.PrimeBoundary

open Filter MeasureTheory
open scoped Topology FourierTransform Convolution NNReal Asymptotics

lemma normalizedPsi_slow_decrease {s t : ℝ} (hst : s ≤ t) :
    normalizedPsi s ≤ Real.exp (t - s) * normalizedPsi t := by
  calc
    _ ≤ Chebyshev.psi (Real.exp t) / Real.exp s := by
      apply div_le_div_of_nonneg_right _ (Real.exp_pos s).le
      exact Chebyshev.psi_mono (Real.exp_le_exp.mpr hst)
    _ = _ := by
      rw [normalizedPsi, Real.exp_sub]
      field_simp

noncomputable def average (b : ContDiffBump (0 : ℝ)) (T : ℝ) : ℝ :=
  ∫ u : ℝ, normalizedPsi (T - u) * b.normed volume u

lemma average_integrable (b : ContDiffBump (0 : ℝ)) (T : ℝ) :
    Integrable (fun u : ℝ ↦ normalizedPsi (T - u) * b.normed volume u) := by
  apply b.integrable_normed.bdd_mul
  · exact (normalizedPsi_measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u ↦ by
      simpa only [Real.norm_of_nonneg (normalizedPsi_nonneg _)] using normalizedPsi_le (T - u)

lemma normed_support_bound (b : ContDiffBump (0 : ℝ)) {u : ℝ}
    (hu : b.normed volume u ≠ 0) : |u| < b.rOut := by
  have hm : u ∈ Function.support (b.normed volume) := hu
  rw [b.support_normed_eq] at hm
  simpa [Metric.mem_ball, Real.dist_eq] using hm

lemma average_error_identity (b : ContDiffBump (0 : ℝ)) {T : ℝ} (hT : b.rOut < T) :
    (error ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun u ↦ (b.normed volume u : ℂ))) T =
      ((average b T - 1 : ℝ) : ℂ) := by
  change (∫ t : ℝ, error t * (b.normed volume (T - t) : ℂ)) = _
  have hflip : (∫ t : ℝ, error t * (b.normed volume (T - t) : ℂ)) =
      ∫ u : ℝ, error (T - u) * (b.normed volume u : ℂ) := by
    simpa using (integral_sub_left_eq_self
      (fun t : ℝ ↦ error t * (b.normed volume (T - t) : ℂ)) volume T).symm
  rw [hflip]
  have heq : (fun u : ℝ ↦ error (T - u) * (b.normed volume u : ℂ)) =
      fun u : ℝ ↦ (((normalizedPsi (T - u) - 1) * b.normed volume u : ℝ) : ℂ) := by
    funext u
    by_cases hu : b.normed volume u = 0
    · simp [hu]
    · have hb := normed_support_bound b hu
      have ht : 0 < T - u := by have := le_abs_self u; linarith
      simp [error, normalizedPsi, Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht]
  rw [heq, integral_complex_ofReal]
  congr 1
  simp_rw [sub_mul, one_mul]
  rw [integral_sub (average_integrable b T) b.integrable_normed, b.integral_normed]
  rfl

/-- Every normalized compact smooth average of the logarithmically rescaled
Chebyshev function converges to one. -/
theorem average_tendsto (b : ContDiffBump (0 : ℝ)) : Tendsto (average b) atTop (𝓝 1) := by
  let k : ℝ → ℂ := fun u ↦ (b.normed volume u : ℂ)
  have hk : HasCompactSupport k :=
    b.hasCompactSupport_normed.comp_left (by simp : ((0 : ℝ) : ℂ) = 0)
  have hkd : ContDiff ℝ 1 k := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have hlim := Complex.continuous_re.tendsto 0 |>.comp (chebyshev_error_smooth_decay hk hkd)
  have hreal : Tendsto (fun T : ℝ ↦ average b T - 1) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop b.rOut] with T hT
    dsimp only [Function.comp_apply]
    rw [average_error_identity b hT, Complex.ofReal_re]
  simpa only [sub_add_cancel, zero_add] using hreal.add_const 1

lemma average_sandwich (b : ContDiffBump (0 : ℝ)) (T : ℝ) :
    average b (T - b.rOut) / Real.exp (2 * b.rOut) ≤ normalizedPsi T ∧
      normalizedPsi T ≤ Real.exp (2 * b.rOut) * average b (T + b.rOut) := by
  constructor
  · apply (div_le_iff₀ (Real.exp_pos _)).mpr
    calc
      _ ≤ ∫ u : ℝ, (Real.exp (2 * b.rOut) * normalizedPsi T) * b.normed volume u := by
        apply integral_mono (average_integrable b _) (b.integrable_normed.const_mul _)
        intro u
        by_cases hu : b.normed volume u = 0
        · simp [hu]
        · have hbu := (abs_lt.mp (normed_support_bound b hu)).1
          have hb := normalizedPsi_slow_decrease (s := T - b.rOut - u) (t := T) (by linarith)
          have he : Real.exp (T - (T - b.rOut - u)) ≤ Real.exp (2 * b.rOut) := by
            apply Real.exp_le_exp.mpr
            have := (abs_lt.mp (normed_support_bound b hu)).2
            linarith
          exact mul_le_mul_of_nonneg_right
            (hb.trans (mul_le_mul_of_nonneg_right he (normalizedPsi_nonneg T)))
            (b.nonneg_normed _)
      _ = normalizedPsi T * Real.exp (2 * b.rOut) := by
        rw [integral_const_mul, b.integral_normed, mul_one, mul_comm]
  · calc
      _ = ∫ u : ℝ, normalizedPsi T * b.normed volume u := by
        rw [integral_const_mul, b.integral_normed, mul_one]
      _ ≤ ∫ u : ℝ, Real.exp (2 * b.rOut) *
          (normalizedPsi (T + b.rOut - u) * b.normed volume u) := by
        apply integral_mono (b.integrable_normed.const_mul _)
          ((average_integrable b _).const_mul _)
        intro u
        by_cases hu : b.normed volume u = 0
        · simp [hu]
        · have hbu := (abs_lt.mp (normed_support_bound b hu)).2
          have hb := normalizedPsi_slow_decrease (s := T) (t := T + b.rOut - u) (by linarith)
          have he : Real.exp (T + b.rOut - u - T) ≤ Real.exp (2 * b.rOut) := by
            apply Real.exp_le_exp.mpr
            have := (abs_lt.mp (normed_support_bound b hu)).1
            linarith
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
            (hb.trans (mul_le_mul_of_nonneg_right he (normalizedPsi_nonneg _)))
            (b.nonneg_normed _)
      _ = _ := integral_const_mul _ _

/-- The full constant-one limit for `exp(-t) ψ(exp t)`. -/
theorem normalizedPsi_tendsto : Tendsto normalizedPsi atTop (𝓝 1) := by
  have he : Tendsto (fun n : ℕ ↦ Real.exp (2 * sigma n)) atTop (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero] using!
      (Real.continuous_exp.tendsto _).comp (sigma_tendsto.const_mul 2)
  have hei : Tendsto (fun n : ℕ ↦ 1 / Real.exp (2 * sigma n)) atTop (𝓝 1) := by
    simpa only [one_div, inv_one] using he.inv₀ one_ne_zero
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨n, hn⟩ := (hei.eventually (Ioi_mem_nhds ha)).exists
    let b : ContDiffBump (0 : ℝ) :=
      ⟨sigma n / 2, sigma n, half_pos (sigma_pos n), half_lt_self (sigma_pos n)⟩
    have hshift : Tendsto (fun T : ℝ ↦ T - b.rOut) atTop atTop := by
      simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-b.rOut) tendsto_id
    have hl := ((average_tendsto b).comp hshift).div_const (Real.exp (2 * b.rOut))
    filter_upwards [hl.eventually (Ioi_mem_nhds hn)] with T hT
    exact hT.trans_le (average_sandwich b T).1
  · intro a ha
    obtain ⟨n, hn⟩ := (he.eventually (Iio_mem_nhds ha)).exists
    let b : ContDiffBump (0 : ℝ) :=
      ⟨sigma n / 2, sigma n, half_pos (sigma_pos n), half_lt_self (sigma_pos n)⟩
    have hshift : Tendsto (fun T : ℝ ↦ T + b.rOut) atTop atTop :=
      tendsto_atTop_add_const_right atTop b.rOut tendsto_id
    have hu := ((average_tendsto b).comp hshift).const_mul (Real.exp (2 * b.rOut))
    simp only [mul_one] at hu
    filter_upwards [hu.eventually (Iio_mem_nhds hn)] with T hT
    exact (average_sandwich b T).2.trans_lt hT

/-- Prime number theorem in the Chebyshev-ψ normalization, with no extra axioms. -/
theorem psi_div_tendsto :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  apply (normalizedPsi_tendsto.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, normalizedPsi, Real.exp_log hx]

lemma sqrt_isLittleO_id : Real.sqrt =o[atTop] (fun x : ℝ ↦ x) := by
  apply (Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall fun x hx ↦ by simp [hx])).mpr
  apply (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = 1 / 2 - 1 by ring,
    Real.rpow_sub hx, Real.rpow_one]

/-- Removing higher prime powers uses Mathlib's `ψ - θ = O(√x)` estimate. -/
theorem theta_div_tendsto :
    Tendsto (fun x : ℝ ↦ Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hdiff := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO_id).tendsto_div_nhds_zero
  have hlim := psi_div_tendsto.sub hdiff
  simpa only [Pi.sub_apply, sub_div, sub_sub_cancel, sub_zero] using hlim


end Erdos241Research.PrimeBoundary
