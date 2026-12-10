import FormalConjecturesUtil

/-! # Pairing the von Mangoldt L-series with a Fourier test -/

open ArithmeticFunction FourierTransform MeasureTheory
open scoped LSeries.notation

namespace Erdos241

/-- An integrable test, modulated by `y`, times the full von Mangoldt L-series
on the vertical line with real part `1 + u`. -/
noncomputable def mangoldtFourierIntegrand (Φ : ℝ → ℂ) (y u t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (t : ℂ)) * Φ t *
    LSeries ↗vonMangoldt ((1 : ℂ) + (u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))

private noncomputable abbrev weight (u : ℝ) (n : ℕ) : ℝ :=
  vonMangoldt n / (n : ℝ) ^ (1 + u)

private lemma vonMangoldt_zero : vonMangoldt 0 = 0 := ArithmeticFunction.map_zero

private lemma weight_nonneg (u : ℝ) (n : ℕ) : 0 ≤ weight u n :=
  div_nonneg vonMangoldt_nonneg (Real.rpow_nonneg n.cast_nonneg _)

private lemma summable_weight {u : ℝ} (hu : 0 < u) : Summable (weight u) := by
  have hs : 1 < ((1 + u : ℝ) : ℂ).re := by simpa using hu
  have h := LSeriesSummable_vonMangoldt hs
  unfold LSeriesSummable at h
  refine h.norm.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq]
  split_ifs with hn
  · simp only [hn, weight, vonMangoldt_zero, zero_div]
  · rw [Complex.norm_of_nonneg vonMangoldt_nonneg, Complex.ofReal_re]

/-- Modulation changes the frequency of the `n`th Dirichlet term to `log n - y`. -/
private lemma modulated_term (u y t : ℝ) (z : ℂ) (n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (t : ℂ)) * z *
        LSeries.term ↗vonMangoldt ((1 : ℂ) + (u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)) n =
      (weight u n : ℂ) * (𝐞 (-(t * (Real.log n - y))) • z) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, mul_zero, weight, vonMangoldt_zero, zero_div,
      Complex.ofReal_zero, zero_mul]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (t : ℂ)) /
      (n : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) = (𝐞 (-(t * (Real.log n - y))) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero hn', ← Complex.natCast_log, div_eq_mul_inv,
      ← Complex.exp_neg, ← Complex.exp_add, Real.fourierChar_apply]
    congr 1
    push_cast
    ring
  rw [Circle.smul_def, smul_eq_mul, ← hphase, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn',
    weight, Complex.ofReal_div, Complex.ofReal_cpow n.cast_nonneg]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_inv_rev]
  ring

private theorem mangoldt_fourier_hasSum (Φ : ℝ → ℂ) (hΦ : Integrable Φ) (y u : ℝ) (hu : 0 < u) :
    Integrable (mangoldtFourierIntegrand Φ y u) ∧
      HasSum (fun n : ℕ ↦ (weight u n : ℂ) * (𝓕 Φ) (Real.log n - y))
        (∫ t, mangoldtFourierIntegrand Φ y u t) := by
  let F (n : ℕ) (t : ℝ) : ℂ := (weight u n : ℂ) * (𝐞 (-(t * (Real.log n - y))) • Φ t)
  have hpoint : mangoldtFourierIntegrand Φ y u = fun t ↦ ∑' n, F n t := by
    funext t
    unfold mangoldtFourierIntegrand LSeries
    rw [← tsum_mul_left]
    exact tsum_congr (modulated_term u y t (Φ t))
  have hF (n : ℕ) : Integrable (F n) := by
    apply Integrable.const_mul
    simpa only [Real.inner_apply] using
      (Real.fourierIntegral_convergent_iff (Real.log n - y)).2 hΦ
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = weight u n * ‖Φ t‖ := by
    simp only [F, norm_mul, Circle.norm_smul, Complex.norm_of_nonneg (weight_nonneg u n)]
  have hw := summable_weight hu
  rw [hpoint]
  constructor
  · refine (hΦ.norm.const_mul (∑' n, weight u n)).mono'
      (.tsum (fun n ↦ (hF n).1)) (ae_of_all _ fun t ↦ ?_)
    have hs : Summable (fun n ↦ ‖F n t‖) := by simpa only [hnorm] using hw.mul_right ‖Φ t‖
    simpa only [hnorm, tsum_mul_right] using norm_tsum_le_tsum_norm hs
  · have hs : Summable (fun n ↦ ∫ t, ‖F n t‖) := by
      simpa only [hnorm, integral_const_mul] using hw.mul_right (∫ t, ‖Φ t‖)
    simpa only [F, integral_const_mul, ← Real.fourier_real_eq] using
      hasSum_integral_of_summable_integral_norm hF hs

/-- For `u > 0` the pairing is integrable, and is the weighted sum of the Fourier test
at the shifted logarithms of the natural numbers. -/
theorem mangoldt_fourier (Φ : ℝ → ℂ) (hΦ : Integrable Φ) (y u : ℝ) (hu : 0 < u) :
    Integrable (mangoldtFourierIntegrand Φ y u) ∧
      (∫ t, mangoldtFourierIntegrand Φ y u t) = ∑' n : ℕ,
        ((vonMangoldt n / (n : ℝ) ^ (1 + u) : ℝ) : ℂ) * (𝓕 Φ) (Real.log n - y) := by
  obtain ⟨hint, hsum⟩ := mangoldt_fourier_hasSum Φ hΦ y u hu
  exact ⟨hint, hsum.tsum_eq.symm⟩

/-- Only prime powers contribute. If the shifted Fourier test has nonpositive real part
there, then so does the entire pairing. -/
theorem mangoldt_fourier_nonpos_of (Φ : ℝ → ℂ) (hΦ : Integrable Φ) (y u : ℝ) (hu : 0 < u)
    (hnonpos : ∀ n : ℕ, IsPrimePow n → ((𝓕 Φ) (Real.log n - y)).re ≤ 0) :
    (∫ t, mangoldtFourierIntegrand Φ y u t).re ≤ 0 := by
  apply (Complex.hasSum_re (mangoldt_fourier_hasSum Φ hΦ y u hu).2).nonpos
  intro n
  rw [Complex.re_ofReal_mul]
  by_cases hn : IsPrimePow n
  · exact mul_nonpos_of_nonneg_of_nonpos (weight_nonneg u n) (hnonpos n hn)
  · simp [weight, vonMangoldt_eq_zero_iff.mpr hn]

end Erdos241
