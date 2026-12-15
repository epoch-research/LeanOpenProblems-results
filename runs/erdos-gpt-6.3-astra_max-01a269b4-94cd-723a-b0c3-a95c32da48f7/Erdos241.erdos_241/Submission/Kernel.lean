import Mathlib

/-! A sign-changing test function for finding prime powers on the log scale. -/

open Filter MeasureTheory Set Real
open scoped FourierTransform SchwartzMap ContDiff Convolution ComplexConjugate

namespace Erdos241.LogPrimes

noncomputable section

private lemma bump_fourier_real (b : ContDiffBump (0 : ℝ)) (x : ℝ) :
    (𝓕 (fun t ↦ (b t : ℂ)) x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, Real.fourier_real_eq_integral_exp_smul, ← integral_conj]
  conv_rhs => rw [← integral_neg_eq_self]
  congr 1
  ext1 t
  simp [b.neg, smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private lemma exists_pos_def :
    ∃ B : ℝ → ℂ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      0 < (B 0).re ∧ ∀ y, 0 ≤ (𝓕 B y).re := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun t ↦ b t
  have hs : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hi := hs.continuous.integrable_of_hasCompactSupport hc (μ := volume)
  refine ⟨g ⋆[ContinuousLinearMap.mul ℂ ℂ] g, ?_, ?_, ?_, ?_⟩
  · exact hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hi.locallyIntegrable hs
  · exact hc.convolution _ hc
  · simp only [convolution_mul, g, zero_sub, b.neg, ← Complex.ofReal_mul,
      integral_complex_ofReal, Complex.ofReal_re]
    have h0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    have hcont := b.continuous.mul b.continuous
    exact integral_pos_of_integrable_nonneg_nonzero hcont
      (hcont.integrable_of_hasCompactSupport (b.hasCompactSupport.mul_left))
      (fun t ↦ mul_self_nonneg _) (x := 0) (by simp [h0])
  · intro y
    rw [Real.fourier_mul_convolution_eq hi hi, Complex.mul_re]
    rw [show (𝓕 g y).im = 0 from bump_fourier_real b y, zero_mul, sub_zero]
    exact mul_self_nonneg _

private lemma fourier_kernel {B : ℝ → ℂ} (hs : ContDiff ℝ ∞ B)
    (hc : HasCompactSupport B) (a y : ℝ) :
    (𝓕 (fun t ↦ (a : ℂ) * B t + deriv (deriv B) t) y).re =
      (a - (2 * π * y)^2) * (𝓕 B y).re := by
  have h1 := contDiff_infty_iff_deriv.mp hs
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  let u := hc.toSchwartzMap hs
  let v := hc.deriv.deriv.toSchwartzMap h2.2
  change (𝓕 ((a : ℂ) • u + v) y).re = _
  rw [FourierTransform.fourier_add, FourierTransform.fourier_smul]
  change ((a : ℂ) * 𝓕 B y + 𝓕 (deriv (deriv B)) y).re = _
  have hi := h1.2.continuous.integrable_of_hasCompactSupport hc.deriv (μ := volume)
  rw [Real.fourier_deriv hi h2.1 v.integrable, Real.fourier_deriv (f := B) u.integrable h1.1 hi]
  simp [smul_eq_mul, Complex.mul_re, Complex.mul_im]
  ring

/-- The real part of the Fourier transform is nonpositive outside a bounded interval,
    but its integral has positive real part. -/
theorem exists_kernel :
    ∃ (k : ℝ → ℂ) (r : ℝ), Continuous k ∧ HasCompactSupport k ∧
      Integrable (𝓕 k) ∧ 0 < (k 0).re ∧ 0 < r ∧
      ∀ y, r ≤ |y| → (𝓕 k y).re ≤ 0 := by
  obtain ⟨B, hs, hc, hp, hn⟩ := exists_pos_def
  obtain ⟨a, ha⟩ := exists_gt (-(deriv (deriv B) 0).re / (B 0).re)
  let k := fun t ↦ (a : ℂ) * B t + deriv (deriv B) t
  have hk : ContDiff ℝ ∞ k := (contDiff_const.mul hs).add
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hs).2).2
  have hkc : HasCompactSupport k := (hc.mul_left (f := fun _ ↦ (a : ℂ))).add hc.deriv.deriv
  obtain ⟨r, hr⟩ := exists_gt (max 1 (a / (2 * π)))
  obtain ⟨hr1, hr2⟩ := max_lt_iff.mp hr
  refine ⟨k, r, hk.continuous, hkc, (𝓕 (hkc.toSchwartzMap hk)).integrable, ?_,
    zero_lt_one.trans hr1, ?_⟩
  · simp only [k, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    linarith [(div_lt_iff₀ hp).mp ha]
  · intro y hy
    rw [fourier_kernel hs hc]
    apply mul_nonpos_of_nonpos_of_nonneg _ (hn y)
    have hc1 : 1 ≤ 2 * π * |y| := one_le_mul_of_one_le_of_one_le
      (by linarith [Real.pi_gt_three]) (hr1.le.trans hy)
    have hc2 : a ≤ 2 * π * |y| := by
      rw [mul_comm]
      exact (div_le_iff₀ (by positivity : 0 < 2 * π)).mp (hr2.le.trans hy)
    rw [mul_pow, ← sq_abs y, ← mul_pow]
    nlinarith

end
end Erdos241.LogPrimes
