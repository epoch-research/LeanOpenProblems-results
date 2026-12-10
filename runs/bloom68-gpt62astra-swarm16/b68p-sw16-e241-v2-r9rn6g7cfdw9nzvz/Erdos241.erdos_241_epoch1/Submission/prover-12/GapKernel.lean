import FormalConjecturesUtil

/-!
# A compactly supported Fourier gap kernel

The convolution square of a real even bump has nonnegative Fourier transform. Adding a
second derivative gives a quadratic Fourier multiplier; dilation places its zeros at `±δ`.
-/

open MeasureTheory FourierTransform SchwartzMap
open scoped ComplexConjugate Convolution ContDiff

namespace GapKernel

private lemma fourier_even_real_im (h : ℝ → ℝ) (he : ∀ t, h (-t) = h t) (x : ℝ) :
    (𝓕 (fun t : ℝ ↦ (h t : ℂ)) x).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  rw [Real.fourier_real_eq, ← integral_conj]
  calc
    _ = ∫ t : ℝ, 𝐞 (-(-t * x)) • (h (-t) : ℂ) := by
      apply integral_congr_ae
      filter_upwards with t
      simp [he, Circle.smul_def, AddChar.map_neg_eq_inv]
    _ = _ := integral_neg_eq_self (fun t : ℝ ↦ 𝐞 (-(t * x)) • (h t : ℂ)) volume

private lemma exists_base :
    ∃ b : 𝓢(ℝ, ℂ), HasCompactSupport (b : ℝ → ℂ) ∧ 0 < (b 0).re ∧
      ∀ x : ℝ, 0 ≤ (𝓕 b x).re := by
  let h : ContDiffBump (0 : ℝ) := default
  have hc : HasCompactSupport (fun t : ℝ ↦ (h t : ℂ)) :=
    h.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  let H : 𝓢(ℝ, ℂ) := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp h.contDiff)
  let b := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) H H
  have hb : (b : ℝ → ℂ) = (H ⋆[ContinuousLinearMap.mul ℂ ℂ] H) :=
    funext (SchwartzMap.convolution_apply _ H H)
  refine ⟨b, ?_, ?_, ?_⟩
  · rw [hb]
    exact HasCompactSupport.convolution _ (show HasCompactSupport (H : ℝ → ℂ) from hc) hc
  · have hzero : b 0 = ((∫ t : ℝ, h t * h t) : ℝ) := by
      rw [hb, convolution_mul]
      change (∫ t : ℝ, (h t : ℂ) * (h (0 - t) : ℂ)) = _
      simp only [zero_sub, h.neg, ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hzero, Complex.ofReal_re]
    apply (h.continuous.mul h.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := 0)
    · exact h.hasCompactSupport.mul_left
    · exact fun t ↦ mul_self_nonneg (h t)
    · have hone : h 0 = 1 := h.eventuallyEq_one.eq_of_nhds
      simp [hone]
  · intro x
    have him : (𝓕 H x).im = 0 := fourier_even_real_im h h.neg x
    rw [show b = SchwartzMap.convolution _ H H from rfl, SchwartzMap.fourier_convolution,
      SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply', Complex.mul_re, him]
    simpa using mul_self_nonneg (𝓕 H x).re

private lemma fourier_deriv_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    𝓕 (derivCLM ℂ ℂ f) x = (2 * Real.pi * Complex.I * x) * 𝓕 f x :=
  congrFun (Real.fourier_deriv f.integrable f.differentiable (derivCLM ℂ ℂ f).integrable) x

private lemma multiplier_re (f : 𝓢(ℝ, ℂ)) (a x : ℝ) :
    (𝓕 (a • f + derivCLM ℂ ℂ (derivCLM ℂ ℂ f)) x).re =
      (a - (2 * Real.pi * x) ^ 2) * (𝓕 f x).re := by
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul, _root_.add_apply, _root_.smul_apply,
    fourier_deriv_apply, fourier_deriv_apply]
  simp [Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

private lemma fourier_dilate (f : ℝ → ℂ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    𝓕 (fun t : ℝ ↦ f (t / r)) x = r • 𝓕 f (r * x) := by
  calc
    _ = ∫ t : ℝ, 𝐞 (-((t / r) * (r * x))) • f (t / r) := by
      rw [Real.fourier_real_eq]
      simp only [← mul_assoc, div_mul_cancel₀ _ hr.ne']
    _ = |r| • 𝓕 f (r * x) := by
      rw [Real.fourier_real_eq]
      exact Measure.integral_comp_div (fun t : ℝ ↦ 𝐞 (-(t * (r * x))) • f t) r
    _ = _ := by rw [abs_of_pos hr]

/-- For every positive gap radius there is a compactly supported Schwartz function whose
real part at zero is positive and whose Fourier transform has nonpositive real part outside
the open gap. -/
theorem exists_gap_kernel (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : 𝓢(ℝ, ℂ), HasCompactSupport (g : ℝ → ℂ) ∧ 0 < (g 0).re ∧
      ∀ x : ℝ, δ ≤ |x| → (𝓕 g x).re ≤ 0 := by
  obtain ⟨b, hbc, hb0, hbF⟩ := exists_base
  let d := derivCLM ℂ ℂ (derivCLM ℂ ℂ b)
  let a := (|(d 0).re| + 1) / (b 0).re
  have ha : 0 < a := div_pos (by positivity) hb0
  let f := a • b + d
  have hfc : HasCompactSupport (f : ℝ → ℂ) := by
    have hc : HasCompactSupport (fun t : ℝ ↦ a • b t) :=
      hbc.comp_left (g := fun z : ℂ ↦ a • z) (smul_zero _)
    exact hc.add hbc.deriv.deriv
  have hf0 : 0 < (f 0).re := by
    change 0 < (a • b 0 + d 0).re
    rw [Complex.add_re, Complex.smul_re, smul_eq_mul]
    dsimp only [a]
    rw [div_mul_cancel₀ _ hb0.ne']
    linarith [neg_abs_le (d 0).re]
  let r := Real.sqrt a / (2 * Real.pi * δ)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hrc : HasCompactSupport (fun t : ℝ ↦ f (t / r)) := by
    simpa only [div_eq_inv_mul, smul_eq_mul] using hfc.comp_smul (inv_ne_zero hr.ne')
  let g : 𝓢(ℝ, ℂ) := hrc.toSchwartzMap ((f.smooth ⊤).comp (contDiff_id.div_const r))
  refine ⟨g, hrc, ?_, ?_⟩
  · change 0 < (f (0 / r)).re
    simpa only [zero_div] using hf0
  · intro x hx
    change (𝓕 (fun t : ℝ ↦ f (t / r)) x).re ≤ 0
    rw [fourier_dilate _ hr, Complex.smul_re, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos hr.le
    change (𝓕 (a • b + derivCLM ℂ ℂ (derivCLM ℂ ℂ b)) (r * x)).re ≤ 0
    rw [multiplier_re]
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (hbF _)
    have hcancel : 2 * Real.pi * r * δ = Real.sqrt a := by
      dsimp only [r]
      field_simp
    have hle : Real.sqrt a ≤ |2 * Real.pi * (r * x)| := calc
      _ = 2 * Real.pi * r * δ := hcancel.symm
      _ ≤ 2 * Real.pi * r * |x| := by gcongr
      _ = _ := by
        rw [abs_mul, abs_mul r, abs_of_pos hr, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
        ring
    have hsq := (sq_le_sq₀ (Real.sqrt_nonneg a) (abs_nonneg _)).2 hle
    simpa only [Real.sq_sqrt ha.le, sq_abs] using hsq

end GapKernel
