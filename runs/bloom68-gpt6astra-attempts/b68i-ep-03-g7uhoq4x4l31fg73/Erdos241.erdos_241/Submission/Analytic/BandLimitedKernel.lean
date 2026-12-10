import FormalConjecturesUtil

/-! Positive normalized kernels with compactly supported Fourier transforms. -/

open MeasureTheory FourierTransform Filter Set
open scoped SchwartzMap Convolution ComplexConjugate Topology Pointwise

namespace Erdos241.Analytic

private lemma fourierInv_ofReal (f : ℝ → ℝ) (x : ℝ) :
    𝓕⁻ (fun t => (f t : ℂ)) x = conj (𝓕 (fun t => (f t : ℂ)) x) := by
  rw [Real.fourierInv_eq, Real.fourier_eq, ← integral_conj]
  apply integral_congr_ae
  filter_upwards with t
  simp [Circle.smul_def, map_mul]

private def kernelBump : ContDiffBump (0 : ℝ) := default

private noncomputable def kernelEta : 𝓢(ℝ, ℂ) :=
  (kernelBump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp kernelBump.contDiff)

private lemma kernelEta_apply (t : ℝ) : kernelEta t = (kernelBump t : ℂ) := rfl

private lemma kernelEta_support : HasCompactSupport (kernelEta : ℝ → ℂ) := by
  exact kernelBump.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)

private lemma kernelEta_even (t : ℝ) : kernelEta (-t) = kernelEta t := by
  simp only [kernelEta_apply, kernelBump.neg]

private lemma kernelEta_fourier_real (t : ℝ) : conj (𝓕 kernelEta t) = 𝓕 kernelEta t := by
  rw [SchwartzMap.fourier_coe]
  change conj (𝓕 (fun t => (kernelBump t : ℂ)) t) = _
  rw [← fourierInv_ofReal]
  rw [Real.fourierInv_eq_fourier_comp_neg]
  apply congrArg (fun f : ℝ → ℂ => 𝓕 f t)
  funext x
  exact congrArg Complex.ofReal (kernelBump.neg x)

private noncomputable def kernelConv : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) kernelEta kernelEta

private lemma kernelConv_support : HasCompactSupport (kernelConv : ℝ → ℂ) := by
  have h := kernelEta_support.convolution (L := ContinuousLinearMap.mul ℂ ℂ)
    (μ := volume) kernelEta_support
  have heq : (kernelConv : ℝ → ℂ) =
      (kernelEta ⋆[ContinuousLinearMap.mul ℂ ℂ] kernelEta) := by
    ext x
    exact SchwartzMap.convolution_apply _ _ _ _
  rw [heq]
  exact h

private noncomputable def kernelRaw : 𝓢(ℝ, ℂ) := 𝓕 kernelConv

private lemma kernelRaw_eq (t : ℝ) : kernelRaw t = (‖𝓕 kernelEta t‖ ^ 2 : ℝ) := by
  change 𝓕 kernelConv t = _
  rw [kernelConv, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change (𝓕 kernelEta t) * (𝓕 kernelEta t) = _
  nth_rw 2 [← kernelEta_fourier_real t]
  simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (𝓕 kernelEta t)

private lemma kernelRaw_nonzero : (kernelRaw 0).re ≠ 0 := by
  have hb0 : kernelBump 0 = 1 :=
    kernelBump.one_of_mem_closedBall (by simp [kernelBump.rIn_pos.le])
  have hb : 0 < ∫ t, kernelBump t :=
    kernelBump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      kernelBump.hasCompactSupport (fun _ => kernelBump.nonneg) (by rw [hb0]; norm_num)
  have hf : 𝓕 kernelEta 0 = ((∫ t, kernelBump t : ℝ) : ℂ) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa [kernelEta_apply] using
      (integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure ℝ)) (f := fun t => kernelBump t))
  rw [kernelRaw_eq, Complex.ofReal_re, hf]
  exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hb.ne'))

private lemma fourierInv_real_smul (c : ℝ) (φ : ℝ → ℂ) :
    𝓕⁻ (c • φ) = c • 𝓕⁻ φ := by
  ext t
  simp only [Real.fourierInv_eq, Pi.smul_apply]
  simp_rw [smul_comm _ c, integral_smul]

/-- There is a nonnegative real-valued integrable kernel of integral one whose
inverse-Fourier datum is continuous and compactly supported. -/
theorem exists_normalized_bandLimited_kernel :
    ∃ K φ : ℝ → ℂ, Integrable K ∧ Continuous φ ∧ HasCompactSupport φ ∧
      K = 𝓕⁻ φ ∧ (∀ t, (K t).im = 0 ∧ 0 ≤ (K t).re) ∧ ∫ t, K t = 1 := by
  let c : ℝ := ∫ t, (kernelRaw t).re
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp kernelRaw.continuous) kernelRaw.integrable.re
    (fun t => by rw [kernelRaw_eq]; exact sq_nonneg _) kernelRaw_nonzero
  have hraw : ∀ t, kernelRaw t = ((kernelRaw t).re : ℂ) := by
    intro t
    simp only [kernelRaw_eq, Complex.ofReal_re]
  have hint : ∫ t, kernelRaw t = (c : ℂ) := by
    calc
      _ = ∫ t, ((kernelRaw t).re : ℂ) := integral_congr_ae (Filter.Eventually.of_forall hraw)
      _ = (c : ℂ) := integral_ofReal
  let ψ : ℝ → ℂ := fun t => kernelConv (-t)
  have hψ : Continuous ψ := kernelConv.continuous.comp continuous_neg
  have hψs : HasCompactSupport ψ :=
    kernelConv_support.comp_homeomorph (Homeomorph.neg ℝ)
  have hFourier : (kernelRaw : ℝ → ℂ) = 𝓕⁻ ψ := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    change 𝓕 (kernelConv : ℝ → ℂ) = 𝓕 (fun x => kernelConv (- -x))
    simp only [neg_neg]
  refine ⟨fun t => c⁻¹ • kernelRaw t, c⁻¹ • ψ, kernelRaw.integrable.smul c⁻¹,
    hψ.const_smul _, ?_, ?_, ?_, ?_⟩
  · exact hψs.comp_left (g := fun z : ℂ => c⁻¹ • z) (smul_zero _)
  · rw [fourierInv_real_smul, ← hFourier]
    rfl
  · intro t
    change (c⁻¹ • kernelRaw t).im = 0 ∧ 0 ≤ (c⁻¹ • kernelRaw t).re
    rw [hraw]
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, Complex.mul_re, sub_zero]
    exact ⟨trivial, mul_nonneg (inv_nonneg.mpr hc.le) (by rw [kernelRaw_eq]; exact sq_nonneg _)⟩
  · rw [integral_smul, hint, Complex.real_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc.ne', Complex.ofReal_one]

/-- Dilation of the inverse Fourier transform, with positive real scale. -/
lemma fourierInv_dilate (φ : ℝ → ℂ) {R : ℝ} (hR : 0 < R) (t : ℝ) :
    𝓕⁻ (fun x => φ (x / R)) t = R • 𝓕⁻ φ (R * t) := by
  simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq, mul_neg, neg_neg]
  calc
    _ = ∫ v : ℝ, 𝐞 ((v / R) * (R * t)) • φ (v / R) := by
      apply integral_congr_ae
      filter_upwards with v
      have he : (v / R) * (R * t) = v * t := by field_simp
      rw [he]
    _ = _ := by
      simpa only [abs_of_pos hR] using
        (Measure.integral_comp_div (fun v : ℝ => 𝐞 (v * (R * t)) • φ v) R)

/-- The absolute integral of any integrable function has arbitrarily small tails. -/
lemma exists_small_norm_tail {K : ℝ → ℂ} (hK : Integrable K) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∫ t in {t : ℝ | A ≤ |t|}, ‖K t‖ < ε := by
  let s : ℕ → Set ℝ := fun n => {t | (n : ℝ) ≤ |t|}
  have hsm : ∀ n, MeasurableSet (s n) := fun n =>
    isClosed_le continuous_const continuous_abs |>.measurableSet
  have hanti : Antitone s := by
    intro n m hnm t ht
    change (n : ℝ) ≤ |t|
    change (m : ℝ) ≤ |t| at ht
    exact le_trans (Nat.cast_le.mpr hnm) ht
  have hempty : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    exact (not_le.mpr hn) (Set.mem_iInter.mp ht n)
  have htend : Tendsto (fun n => ∫ t in s n, ‖K t‖) atTop (𝓝 0) := by
    simpa [hempty] using tendsto_setIntegral_of_antitone hsm hanti
      (show ∃ n, IntegrableOn (fun t => ‖K t‖) (s n) from ⟨0, hK.norm.integrableOn⟩)
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop 0).and
    (htend.eventually_lt_const hε)).exists
  exact ⟨n, Nat.cast_pos.mpr hn, hsmall⟩

private lemma dilate_tail_set {R : ℝ} (hR : 0 < R) (h : ℝ) :
    R • {t : ℝ | h ≤ |t|} = {t : ℝ | R * h ≤ |t|} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change R * h ≤ |R * x|
    rw [abs_mul, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hx hR.le
  · intro hy
    refine ⟨y / R, ?_, ?_⟩
    · change h ≤ |y / R|
      rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
      simpa [mul_comm] using hy
    · change R * (y / R) = y
      field_simp

/-- Exact change of variables for the norm tail of a dilated kernel. -/
lemma norm_tail_dilate (K : ℝ → ℂ) {R : ℝ} (hR : 0 < R) (h : ℝ) :
    (∫ t in {t : ℝ | h ≤ |t|}, ‖R • K (R * t)‖) =
      ∫ t in {t : ℝ | R * h ≤ |t|}, ‖K t‖ := by
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rw [integral_const_mul]
  have hc := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ)
    (fun t => ‖K t‖) {t : ℝ | h ≤ |t|} hR
  simp only [smul_eq_mul, Module.finrank_self, pow_one, dilate_tail_set hR] at hc
  rw [hc, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]

/-- Positive, normalized, band-limited kernels can have arbitrarily small mass
outside any prescribed neighborhood of the origin. -/
theorem exists_bandLimited_kernel {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    ∃ K φ : ℝ → ℂ, Integrable K ∧ Continuous φ ∧ HasCompactSupport φ ∧
      K = 𝓕⁻ φ ∧ (∀ t, (K t).im = 0 ∧ 0 ≤ (K t).re) ∧
      (∫ t, K t) = 1 ∧ (∫ t in {t : ℝ | h ≤ |t|}, ‖K t‖) < ε := by
  obtain ⟨K, φ, hK, hφ, hφs, hF, hpos, hint⟩ := exists_normalized_bandLimited_kernel
  obtain ⟨A, hA, htail⟩ := exists_small_norm_tail hK hε
  let R := A / h
  have hR : 0 < R := div_pos hA hh
  have hRh : R * h = A := div_mul_cancel₀ _ hh.ne'
  refine ⟨fun t => R • K (R * t), fun x => φ (x / R),
    (hK.comp_mul_left' hR.ne').smul R, hφ.comp (continuous_id.div_const R), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.comp_def, div_eq_mul_inv, mul_comm]
      using hφs.comp_homeomorph (Homeomorph.mulLeft₀ R⁻¹ (inv_ne_zero hR.ne'))
  · ext t
    rw [fourierInv_dilate φ hR, ← hF]
  · intro t
    change (R • K (R * t)).im = 0 ∧ 0 ≤ (R • K (R * t)).re
    simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, zero_mul, add_zero, Complex.mul_re, sub_zero, (hpos (R * t)).1]
    exact ⟨by simp, mul_nonneg hR.le (hpos _).2⟩
  · rw [integral_smul, Measure.integral_comp_mul_left, hint,
      abs_of_pos (inv_pos.mpr hR), smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  · simpa only [norm_tail_dilate K hR h, hRh] using htail

end Erdos241.Analytic
