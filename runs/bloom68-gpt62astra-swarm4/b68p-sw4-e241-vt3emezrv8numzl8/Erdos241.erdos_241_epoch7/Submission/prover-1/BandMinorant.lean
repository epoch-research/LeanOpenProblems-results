import FormalConjecturesUtil

/-! # A compactly supported test function with a Fourier sign cutoff -/

open MeasureTheory FourierTransform
open scoped SchwartzMap Convolution ContDiff ComplexConjugate Real

namespace Erdos241

/-- The self-convolution of an even real bump is positive at zero and has
nonnegative Fourier transform. -/
private theorem exists_positive_kernel :
    ∃ k : 𝓢(ℝ, ℂ), HasCompactSupport k ∧ 0 < (k 0).re ∧
      ∀ y : ℝ, 0 ≤ (𝓕 k y).re := by
  let b : ContDiffBump (0 : ℝ) := default
  have hb : HasCompactSupport (fun x : ℝ ↦ (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let h : 𝓢(ℝ, ℂ) := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have heven : (fun x : ℝ ↦ h (-x)) = (h : ℝ → ℂ) :=
    funext fun x ↦ congrArg Complex.ofReal (b.neg x)
  have hreal (x : ℝ) : conj (h x) = h x := Complex.conj_ofReal _
  have hconj (y : ℝ) : conj (𝓕 h y) = 𝓕 h y := calc
    conj (𝓕 h y) = 𝓕⁻ (h : ℝ → ℂ) y := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourierInv_eq, ← integral_conj]
      simp only [Circle.smul_def, smul_eq_mul, map_mul, hreal, ← Circle.coe_inv_eq_conj,
        AddChar.map_neg_eq_inv, inv_inv]
    _ = 𝓕 h y := by rw [Real.fourierInv_eq_fourier_comp_neg, heven]; rfl
  let k := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h h
  have hk : (k : ℝ → ℂ) = (h ⋆[ContinuousLinearMap.mul ℂ ℂ] h) :=
    funext (SchwartzMap.convolution_apply _ h h)
  refine ⟨k, ?_, ?_, ?_⟩
  · rw [hk]
    exact hb.convolution _ hb
  · have hk0 : k 0 = ((∫ x : ℝ, b x ^ 2 : ℝ) : ℂ) := by
      rw [hk, convolution_mul]
      change (∫ t : ℝ, (b t : ℂ) * (b (0 - t) : ℂ)) = _
      simp only [zero_sub, b.neg, pow_two, ← Complex.ofReal_mul, integral_complex_ofReal]
    rw [hk0, Complex.ofReal_re]
    have hbc : Continuous (fun x : ℝ ↦ b x ^ 2) := b.continuous.pow 2
    have hbsc : HasCompactSupport (fun x : ℝ ↦ b x ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (zero_pow (by decide))
    have hb0 : b (0 : ℝ) ≠ 0 := (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne'
    exact hbc.integral_pos_of_hasCompactSupport_nonneg_nonzero hbsc
      (fun x ↦ sq_nonneg _) (pow_ne_zero 2 hb0)
  · intro y
    have hsq := Complex.mul_conj (𝓕 h y)
    rw [hconj] at hsq
    change 0 ≤ (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) h h) y).re
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply,
      ContinuousLinearMap.mul_apply', hsq, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

private theorem fourier_schwartz_deriv (f : 𝓢(ℝ, ℂ)) (y : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ f) y = (2 * Real.pi * Complex.I * y) * 𝓕 f y :=
  congrFun (Real.fourier_deriv f.integrable f.differentiable
    (SchwartzMap.derivCLM ℂ ℂ f).integrable) y

private theorem fourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (y : ℝ) :
    𝓕 (fun x : ℝ ↦ f (x / a)) y = a • 𝓕 f (a * y) := by
  calc
    _ = ∫ x : ℝ, (fun v : ℝ ↦ 𝐞 (-(v * (a * y))) • f v) (x / a) := by
      simp only [Real.fourier_real_eq, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
    _ = _ := by
      simpa only [abs_of_pos ha, Real.fourier_real_eq] using
        Measure.integral_comp_div (fun v : ℝ ↦ 𝐞 (-(v * (a * y))) • f v) a

/-- For every positive bandwidth there is a compactly supported continuous test
function whose Fourier transform has positive mass but nonpositive real part
outside that band. -/
theorem exists_band_minorant (eps : ℝ) (heps : 0 < eps) :
    ∃ Φ : ℝ → ℂ, Continuous Φ ∧ HasCompactSupport Φ ∧ Integrable (𝓕 Φ) ∧
      0 < (∫ y, 𝓕 Φ y).re ∧ ∀ y : ℝ, eps ≤ |y| → (𝓕 Φ y).re ≤ 0 := by
  obtain ⟨k, hk, hk0, hFk⟩ := exists_positive_kernel
  let D := SchwartzMap.derivCLM ℂ ℂ
  let d := (D (D k) 0).re
  let A : ℝ := (|d| + 1) / (k 0).re
  have hA : 0 < A := div_pos (by positivity) hk0
  let u : 𝓢(ℝ, ℂ) := A • k + D (D k)
  have hu0 : 0 < (u 0).re := by
    change 0 < (A • k 0 + D (D k) 0).re
    rw [Complex.add_re, Complex.smul_re, smul_eq_mul]
    change 0 < (|d| + 1) / (k 0).re * (k 0).re + d
    rw [div_mul_cancel₀ _ hk0.ne']
    linarith [neg_abs_le d]
  have hu : HasCompactSupport u :=
    (hk.comp_left (g := fun z : ℂ ↦ A • z) (smul_zero _)).add hk.deriv.deriv
  have hFu (y : ℝ) : (𝓕 u y).re = (A - (2 * Real.pi * y) ^ 2) * (𝓕 k y).re := by
    change (𝓕 (A • k + D (D k)) y).re = _
    rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
    change (A • 𝓕 k y + 𝓕 (D (D k)) y).re = _
    rw [fourier_schwartz_deriv (D k) y, fourier_schwartz_deriv k y]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  -- Dilate so the multiplier changes sign precisely at |y| = eps.
  let a := Real.sqrt A / (2 * Real.pi * eps)
  have ha : 0 < a := by dsimp [a]; positivity
  let Φ : ℝ → ℂ := fun x ↦ u (x / a)
  have hΦ : ContDiff ℝ ∞ Φ := (u.smooth _).comp (contDiff_id.div_const a)
  have hΦc : HasCompactSupport Φ := by
    simpa only [Φ, div_eq_inv_mul, smul_eq_mul] using hu.comp_smul (inv_ne_zero ha.ne')
  have hΦi : Integrable (𝓕 Φ) := (𝓕 (hΦc.toSchwartzMap hΦ)).integrable
  refine ⟨Φ, hΦ.continuous, hΦc, hΦi, ?_, ?_⟩
  · have hinv := (hΦ.continuous.integrable_of_hasCompactSupport hΦc).fourierInv_fourier_eq hΦi
      (v := 0) hΦ.continuous.continuousAt
    have hmass : (∫ y, 𝓕 Φ y) = Φ 0 := by simpa [Real.fourierInv_eq] using hinv
    simpa only [hmass, Φ, zero_div] using hu0
  · intro y hy
    have hcut : 2 * Real.pi * (a * eps) = Real.sqrt A := by
      dsimp [a]
      field_simp [heps.ne', Real.pi_ne_zero]
    have hle : A ≤ (2 * Real.pi * (a * y)) ^ 2 := calc
      A = (2 * Real.pi * (a * eps)) ^ 2 := by rw [hcut, Real.sq_sqrt hA.le]
      _ ≤ (2 * Real.pi * (a * |y|)) ^ 2 := by gcongr
      _ = (2 * Real.pi * (a * y)) ^ 2 := by simp only [mul_pow, sq_abs]
    change (𝓕 (fun x : ℝ ↦ u (x / a)) y).re ≤ 0
    rw [fourier_dilate _ ha, Complex.smul_re, smul_eq_mul]
    change a * (𝓕 u (a * y)).re ≤ 0
    rw [hFu]
    exact mul_nonpos_of_nonneg_of_nonpos ha.le
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (hFk _))

end Erdos241
