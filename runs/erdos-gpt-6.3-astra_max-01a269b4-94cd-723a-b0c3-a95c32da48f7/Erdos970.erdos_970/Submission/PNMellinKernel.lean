import Submission.PNMellinAbs

/-! # Mellin inversion for the linear cutoff in the smoothed Perron formula -/

set_option autoImplicit false
noncomputable section
namespace E970.PN.MellinPerron
open MeasureTheory Real Set

/-- Mellin transform of `max (1 - y) 0` on the positive real axis. -/
def kernel (s : ℂ) : ℂ := 1 / (s * (s + 1))

/- We extend the ramp by zero to `y ≤ 0` in order to apply the transforms of
   powers restricted to `(0, 1]`. Only continuity at positive `y` is needed. -/
private def cutoff (y : ℝ) : ℂ :=
  (Ioc 0 1).indicator (fun _ ↦ (1 : ℂ)) y -
    (Ioc 0 1).indicator (fun t : ℝ ↦ (t : ℂ) ^ (1 : ℂ)) y

private lemma cutoff_eq {y : ℝ} (hy : 0 < y) : cutoff y = ↑(max (1 - y) 0) := by
  by_cases hy' : y ≤ 1
  · have hyI : y ∈ Ioc (0 : ℝ) 1 := ⟨hy, hy'⟩
    simp [cutoff, indicator_of_mem hyI, max_eq_left (sub_nonneg.mpr hy')]
  · have hyI : y ∉ Ioc (0 : ℝ) 1 := fun h ↦ hy' h.2
    simp [cutoff, indicator_of_notMem hyI, max_eq_right (sub_nonpos.mpr (le_of_not_ge hy'))]

private lemma cutoff_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt cutoff y := by
  have h : Continuous (fun t : ℝ ↦ (↑(max (1 - t) 0) : ℂ)) := by fun_prop
  refine h.continuousAt.congr ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht using (cutoff_eq ht).symm

private lemma hasMellin_cutoff {s : ℂ} (hs : 0 < s.re) : HasMellin cutoff s (kernel s) := by
  have hs' : 0 < s.re + (1 : ℂ).re := by simp; linarith
  have h₁ := hasMellin_one_Ioc hs
  have h₂ := hasMellin_cpow_Ioc 1 hs'
  have H := hasMellin_sub h₁.1 h₂.1
  have hne : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hne' : s + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by rwa [Complex.add_re])
  rw [h₁.2, h₂.2, show 1 / s - 1 / (s + 1) = kernel s by
    unfold kernel
    field_simp
    ring] at H
  exact H

variable {c : ℝ}

theorem kernel_continuous (hc : 1 < c) : Continuous (fun t ↦ kernel (Line c t)) := by
  have h := line_continuous c
  refine continuous_const.div (h.mul (h.add continuous_const)) fun t ↦ ?_
  exact mul_ne_zero (Complex.ne_zero_of_re_pos (by rw [line_re]; linarith))
    (Complex.ne_zero_of_re_pos (by rw [Complex.add_re, line_re, Complex.one_re]; linarith))

/-- Absolute convergence of the Mellin kernel on a vertical line. -/
theorem kernel_integrable (hc : 1 < c) : Integrable (fun t ↦ kernel (Line c t)) := by
  refine integrable_inv_one_add_sq.mono' (kernel_continuous hc).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have him : (Line c t).im = t := by simp [Line]
  have h₁ : 1 + t ^ 2 ≤ ‖Line c t‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, line_re, him]
    nlinarith
  have h₂ : ‖Line c t‖ ≤ ‖Line c t + 1‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, line_re, him]
    nlinarith
  rw [kernel, norm_div, norm_one, norm_mul, one_div]
  refine inv_anti₀ (by positivity) (h₁.trans ?_)
  rw [sq]
  exact mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)

/-- Mellin inversion at a positive real argument, with the normalization of `ramp`. -/
theorem inverse_cutoff (hc : 1 < c) {y : ℝ} (hy : 0 < y) :
    (1 / (2 * π : ℂ)) * (∫ t : ℝ, (y : ℂ) ^ (-Line c t) * kernel (Line c t)) =
      ↑(max (1 - y) 0) := by
  have hc₀ : 0 < c := by linarith
  have hK (t : ℝ) : mellin cutoff (Line c t) = kernel (Line c t) :=
    (hasMellin_cutoff (by rwa [line_re] : 0 < (Line c t).re)).2
  have hi : Complex.VerticalIntegrable (mellin cutoff) c :=
    (kernel_integrable hc).congr (Filter.Eventually.of_forall fun t ↦ (hK t).symm)
  have h := mellinInv_mellin_eq c cutoff hy (hasMellin_cutoff (s := c) hc₀).1 hi
    (cutoff_continuousAt hy)
  simp only [mellinInv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul, cutoff_eq hy] at h
  simp only [← hK]
  exact h

end E970.PN.MellinPerron
