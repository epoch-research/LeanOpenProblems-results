import Submission.PrimeDistribution.Contour
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# Newman's Tauberian theorem

A bounded measurable function whose Laplace transform continues analytically
across the closed right half-plane has a convergent improper integral.
The proof uses rectangular contours and the kernel `1 / z + z / R^2`.

`newman_tauberian` is a general analytic result, with no number-theoretic hypothesis.
-/

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Erdos241.PrimeDistribution

noncomputable def weighted (F : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (T * z) * F z * newmanKernel R z

noncomputable def newmanNumerator (F : ℂ → ℂ) (T R : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (T * z) * F z * (1 + z^2 / (R : ℂ)^2)

lemma weighted_eq (F : ℂ → ℂ) (T R : ℝ) :
    weighted F T R = fun z => newmanNumerator F T R z / z := by
  ext z
  simp only [weighted, newmanNumerator, newmanKernel_eq, mul_div_assoc]

lemma differentiableOn_newmanNumerator {F : ℂ → ℂ} {S : Set ℂ}
    (hF : DifferentiableOn ℂ F S) (T R : ℝ) :
    DifferentiableOn ℂ (newmanNumerator F T R) S := by
  have he : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (T * z)) S := by fun_prop
  have hp : DifferentiableOn ℂ (fun z : ℂ => 1 + z^2 / (R : ℂ)^2) S := by fun_prop
  exact (he.mul hF).mul hp

lemma borderIntegrable_weighted {F : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Icc a R ×ℂ Icc (-R) R)) (T : ℝ) :
    RectangleBorderIntegrable (weighted F T R) ⟨a, -R⟩ ⟨R, R⟩ := by
  rw [weighted_eq]
  exact borderIntegrable_div ha hR (differentiableOn_newmanNumerator hF T R).continuousOn

lemma rectangleIntegral_weighted {F : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Icc a R ×ℂ Icc (-R) R)) (T : ℝ) :
    rectangleIntegral (weighted F T R) ⟨a, -R⟩ ⟨R, R⟩ = 2 * Real.pi * I * F 0 := by
  rw [weighted_eq, rectangle_cauchy ha hR (differentiableOn_newmanNumerator hF T R)]
  simp [newmanNumerator]

lemma continuousOn_kernel_comp {S : Set ℝ} {z : ℝ → ℂ}
    (hz : ContinuousOn z S) (hn : ∀ x ∈ S, z x ≠ 0) (R : ℝ) :
    ContinuousOn (fun x => newmanKernel R (z x)) S :=
  (hz.inv₀ hn).add (hz.div_const _)

lemma tendsto_leftContour_weighted {F : ℂ → ℂ} {a R : ℝ} (ha : a < 0) (hR : 0 < R)
    (hF : ContinuousOn F (Icc a R ×ℂ Icc (-R) R)) :
    Tendsto (fun T : ℝ => leftContour (weighted F T R) a R) atTop (𝓝 0) := by
  have hhor (y : ℝ) (hy : y ∈ Icc (-R) R) (hy0 : y ≠ 0) :
      ContinuousOn (fun x : ℝ => F ((x : ℂ) + y * I) * newmanKernel R ((x : ℂ) + y * I))
        (Icc a 0) := by
    apply ContinuousOn.mul
    · apply hF.comp (by fun_prop)
      intro x hx
      simp only [mem_reProdIm, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
      exact ⟨⟨hx.1, hx.2.trans hR.le⟩, hy⟩
    · exact continuousOn_kernel_comp (by fun_prop) (fun _ _ => re_add_im_ne_zero_of_im hy0) R
  have hver : ContinuousOn
      (fun y : ℝ => F ((a : ℂ) + y * I) * newmanKernel R ((a : ℂ) + y * I)) (Icc (-R) R) := by
    apply ContinuousOn.mul
    · apply hF.comp (by fun_prop)
      intro y hy
      simp only [mem_reProdIm, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
      exact ⟨⟨le_rfl, ha.le.trans hR.le⟩, hy⟩
    · exact continuousOn_kernel_comp (by fun_prop) (fun _ _ => re_add_im_ne_zero_of_re ha.ne) R
  have h := tendsto_leftContour_exp_mul (H := fun z => F z * newmanKernel R z) ha hR
    (by simpa [ofReal_neg, sub_eq_add_neg] using hhor (-R) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hR.ne'))
    (hhor R ⟨by linarith, le_rfl⟩ hR.ne') hver
  simpa [leftContour, weighted, mul_assoc] using h

/-- Newman's Tauberian theorem, with the analytic continuation hypothesis expressed
using a family of rectangles crossing the imaginary axis. -/
theorem newman_of_rectangles {g : ℝ → ℂ} {F : ℂ → ℂ} {M : ℝ}
    (hg : Measurable g) (hM : ∀ t, ‖g t‖ ≤ M)
    (hF : ∀ R : ℝ, 0 < R → ∃ a : ℝ, a < 0 ∧
      DifferentiableOn ℂ F (Icc a R ×ℂ Icc (-R) R))
    (heq : ∀ s : ℂ, 0 < s.re → F s = laplace g s) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 (F 0)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (g 0)).trans (hM 0)
  have hc : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp
  have hzero : Tendsto (fun T : ℝ =>
      2 * (Real.pi : ℂ) * I * (F 0 - truncatedLaplace g T 0)) atTop (𝓝 0) := by
    apply NormedAddGroup.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨R, hRmax⟩ := exists_gt (max (0 : ℝ) (48 * M / ε))
    have hR : 0 < R := (le_max_left _ _).trans_lt hRmax
    have hlarge : 48 * M / ε < R := (le_max_right _ _).trans_lt hRmax
    have hsmall : 24 * M / R < ε / 2 := by
      have h := (div_lt_iff₀ hε).mp hlarge
      apply (div_lt_iff₀ hR).mpr
      nlinarith
    obtain ⟨a, ha, hFa⟩ := hF R hR
    have hleft := (tendsto_leftContour_weighted ha hR hFa.continuousOn).norm
    have hleftsmall : ∀ᶠ T : ℝ in atTop, ‖leftContour (weighted F T R) a R‖ < ε / 2 :=
      hleft.eventually (gt_mem_nhds (by simpa using half_pos hε))
    filter_upwards [eventually_ge_atTop (0 : ℝ), hleftsmall] with T hT hleftT
    have hFT := (differentiable_truncatedLaplace hg hM hT).differentiableOn
      (s := Icc (-R) R ×ℂ Icc (-R) R)
    have hFb := borderIntegrable_weighted ha hR hFa T
    have hFTb := borderIntegrable_weighted (neg_neg_of_pos hR) hR hFT T
    have hresF := rectangleIntegral_weighted ha hR hFa T
    have hresFT := rectangleIntegral_weighted (neg_neg_of_pos hR) hR hFT T
    rw [rectangleIntegral_eq_left_add_right ha.le hR.le hFb] at hresF
    rw [rectangleIntegral_eq_left_add_right (neg_nonpos.mpr hR.le) hR.le hFTb] at hresFT
    have hright : ‖rightContour (weighted F T R) R -
        rightContour (weighted (truncatedLaplace g T) T R) R‖ ≤ 12 * M / R := by
      have hr := norm_rightContour_mul_newmanKernel (H := fun z =>
        Complex.exp (T * z) * (F z - truncatedLaplace g T z)) hM0 hR
        (fun z hz => by rw [heq z hz]; exact norm_exp_mul_laplace_sub_truncated_le hg hM hT hz)
      have he : (fun z => Complex.exp (T * z) * (F z - truncatedLaplace g T z) * newmanKernel R z) =
          (fun z => weighted F T R z - weighted (truncatedLaplace g T) T R z) := by
        ext z
        simp only [weighted]
        ring
      rw [he, rightContour_sub (rightContourIntegrable_of_border ha.le hR.le hFb)
        (rightContourIntegrable_of_border (neg_nonpos.mpr hR.le) hR.le hFTb)] at hr
      exact hr
    have hleftFT : ‖leftContour (weighted (truncatedLaplace g T) T R) (-R) R‖ ≤ 12 * M / R :=
      norm_leftContour_mul_newmanKernel hM0 hR
        (fun z hz => norm_exp_mul_truncatedLaplace_le hM hT hz)
    have hid : 2 * (Real.pi : ℂ) * I * (F 0 - truncatedLaplace g T 0) =
        (rightContour (weighted F T R) R - rightContour (weighted (truncatedLaplace g T) T R) R) +
        leftContour (weighted F T R) a R - leftContour (weighted (truncatedLaplace g T) T R) (-R) R := by
      linear_combination -hresF + hresFT
    rw [hid]
    have hn1 := norm_sub_le
      ((rightContour (weighted F T R) R - rightContour (weighted (truncatedLaplace g T) T R) R) +
        leftContour (weighted F T R) a R)
      (leftContour (weighted (truncatedLaplace g T) T R) (-R) R)
    have hn2 := norm_add_le
      (rightContour (weighted F T R) R - rightContour (weighted (truncatedLaplace g T) T R) R)
      (leftContour (weighted F T R) a R)
    have hsplit : 24 * M / R = 12 * M / R + 12 * M / R := by ring
    rw [hsplit] at hsmall
    linarith
  have hzero' : Tendsto (fun T : ℝ => F 0 - truncatedLaplace g T 0) atTop (𝓝 0) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul, mul_zero] using
      hzero.const_mul (2 * (Real.pi : ℂ) * I)⁻¹
  have hlim : Tendsto (fun T : ℝ => truncatedLaplace g T 0) atTop (𝓝 (F 0)) := by
    simpa using (tendsto_const_nhds (x := F 0)).sub hzero'
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp [truncatedLaplace, intervalIntegral.integral_of_le hT]

lemma exists_rectangle_subset_of_rightHalfPlane {U : Set ℂ}
    (hU : IsOpen U) (hhalf : {z : ℂ | 0 ≤ z.re} ⊆ U) {R : ℝ} (hR : 0 < R) :
    ∃ a : ℝ, a < 0 ∧ (Icc a R ×ℂ Icc (-R) R) ⊆ U := by
  let S : Set ℂ := Icc 0 R ×ℂ Icc (-R) R
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨δ, hδ, hδU⟩ := hS.exists_cthickening_subset_open hU
    (fun z hz => hhalf hz.1.1)
  refine ⟨-δ, neg_neg_of_pos hδ, ?_⟩
  intro z hz
  by_cases hre : 0 ≤ z.re
  · exact hhalf hre
  · apply hδU
    apply Metric.mem_cthickening_of_dist_le z (z.im * I) δ S
    · simp only [S, mem_reProdIm, mul_re, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_zero, mul_one, sub_zero, add_zero]
      exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
    · have he : z - z.im * I = (z.re : ℂ) := by apply Complex.ext <;> simp
      rw [dist_eq_norm, he, norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hre)]
      linarith [hz.1.1]

/-- **Newman's Tauberian theorem** for a bounded measurable function on the half-line.
Its Laplace transform is assumed to have an analytic continuation to an open set
containing the closed right half-plane. The conclusion is convergence of the
improper integral, not absolute integrability. -/
theorem newman_tauberian {g : ℝ → ℂ} {F : ℂ → ℂ} {M : ℝ} {U : Set ℂ}
    (hg : Measurable g) (hM : ∀ t, ‖g t‖ ≤ M)
    (hU : IsOpen U) (hhalf : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hF : AnalyticOnNhd ℂ F U)
    (heq : ∀ s : ℂ, 0 < s.re → F s = laplace g s) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 (F 0)) := by
  apply newman_of_rectangles hg hM _ heq
  intro R hR
  obtain ⟨a, ha, hsub⟩ := exists_rectangle_subset_of_rightHalfPlane hU hhalf hR
  exact ⟨a, ha, hF.differentiableOn.mono hsub⟩

end Erdos241.PrimeDistribution
