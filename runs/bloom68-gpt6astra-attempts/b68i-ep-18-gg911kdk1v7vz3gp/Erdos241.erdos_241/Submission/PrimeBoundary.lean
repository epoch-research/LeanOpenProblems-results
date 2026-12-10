import Submission.SmoothTauberian

set_option autoImplicit false

/-! # Concrete boundary data for the Chebyshev function

This file uses only Mathlib and the proved Fourier/DCT lemmas. The pole-subtracted
von Mangoldt L-series is the modulus-one instance of `PrimesInAP`.
-/

namespace Erdos241Research.PrimeBoundary

open Filter MeasureTheory ArithmeticFunction
open scoped Topology FourierTransform NNReal

noncomputable def remainder (s : ℂ) : ℂ :=
  vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) s

lemma remainder_continuous : ContinuousOn remainder {s : ℂ | 1 ≤ s.re} :=
  vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)

lemma remainder_eq {s : ℂ} (hs : 1 < s.re) :
    remainder s = LSeries (fun n : ℕ ↦ (vonMangoldt n : ℂ)) s - 1 / (s - 1) := by
  have hall : {n : ℕ | (n : ZMod 1) = 1} = Set.univ :=
    Set.eq_univ_of_forall (fun n ↦ Subsingleton.elim _ _)
  simpa [remainder, vonMangoldt.residueClass, hall] using
    vonMangoldt.eqOn_LFunctionResidueClassAux (a := (1 : ZMod 1)) isUnit_one hs

/-- The continuous boundary value of the Laplace transform of
`exp(-t) * ψ(exp t) - 1` on the positive half-line. -/
noncomputable def laplaceRemainder (z : ℂ) : ℂ :=
  (remainder (1 + z) - 1) / (1 + z)

lemma laplaceRemainder_continuous :
    ContinuousOn laplaceRemainder {z : ℂ | 0 ≤ z.re} := by
  apply ContinuousOn.div
  · exact (remainder_continuous.comp (continuous_const.add continuous_id).continuousOn
      (fun z hz ↦ by simpa using hz)).sub continuousOn_const
  · fun_prop
  · intro z hz
    apply Complex.ne_zero_of_re_pos
    change 0 < 1 + z.re
    have hz' : 0 ≤ z.re := hz
    linarith

lemma laplaceRemainder_eq {z : ℂ} (hz : 0 < z.re) :
    laplaceRemainder z =
      LSeries (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (1 + z) / (1 + z) - 1 / z := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hz1 : 1 + z ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using (show 0 < 1 + z.re by linarith))
  rw [laplaceRemainder, remainder_eq (by simpa using hz)]
  simp only [add_sub_cancel_left]
  field_simp
  ring

lemma sum_vonMangoldt_eq_psi (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, vonMangoldt k) = Chebyshev.psi n := by
  have hset : Finset.Icc 1 n = Finset.Ioc 0 n := by ext k; simp; omega
  simp [Chebyshev.psi, hset]

lemma psi_sum_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, vonMangoldt k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨Real.log 4 + 4, Eventually.of_forall fun n ↦ ?_⟩
  simpa [sum_vonMangoldt_eq_psi, Real.norm_of_nonneg (Chebyshev.psi_nonneg _)] using
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)

lemma lseries_integral {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (vonMangoldt n : ℂ)) s =
      s * ∫ x in Set.Ioi (1 : ℝ), (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hi := LSeries_eq_mul_integral_of_nonneg (vonMangoldt ·) zero_le_one hs
    psi_sum_isBigO (fun n ↦ vonMangoldt_nonneg)
  convert hi using 3
  ext x
  rw [← Complex.ofReal_sum]
  congr 2

noncomputable def error (t : ℝ) : ℂ :=
  (Set.Ioi (0 : ℝ)).indicator
    (fun t ↦ (((Chebyshev.psi (Real.exp t) / Real.exp t - 1 : ℝ) : ℂ))) t

noncomputable def bound : ℝ := Real.log 4 + 5

lemma bound_pos : 0 < bound := by
  have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  dsimp [bound]
  linarith

lemma error_eq_zero {t : ℝ} (ht : t ≤ 0) : error t = 0 := by
  exact Set.indicator_of_notMem (by simpa using ht) _

lemma error_measurable : Measurable error := by
  apply Measurable.indicator _ measurableSet_Ioi
  exact Complex.continuous_ofReal.measurable.comp
    (((Chebyshev.psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp).sub
      measurable_const)

lemma error_bound (t : ℝ) : ‖error t‖ ≤ bound := by
  by_cases ht : 0 < t
  · rw [error, Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht, Complex.norm_real, Real.norm_eq_abs]
    have hn : 0 ≤ Chebyshev.psi (Real.exp t) / Real.exp t :=
      div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le
    have hu : Chebyshev.psi (Real.exp t) / Real.exp t ≤ Real.log 4 + 4 := by
      rw [div_le_iff₀ (Real.exp_pos t)]
      exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hn, abs_one]; dsimp [bound]; linarith)
  · rw [error_eq_zero (le_of_not_gt ht), norm_zero]
    exact bound_pos.le

noncomputable def regularized (σ t : ℝ) : ℂ := Real.exp (-σ * t) • error t

lemma regularized_measurable (σ : ℝ) : Measurable (regularized σ) := by
  exact (Real.measurable_exp.comp (measurable_const.mul measurable_id)).smul error_measurable

lemma regularized_bound {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    ‖regularized σ t‖ ≤ bound := by
  by_cases ht : 0 < t
  · rw [regularized, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply (mul_le_mul_of_nonneg_left (error_bound t) (Real.exp_pos _).le).trans
    exact mul_le_of_le_one_left bound_pos.le (Real.exp_le_one_iff.mpr (by nlinarith))
  · simp only [regularized, error_eq_zero (le_of_not_gt ht), smul_zero, norm_zero]
    exact bound_pos.le

lemma regularized_integrable {σ : ℝ} (hσ : 0 < σ) : Integrable (regularized σ) := by
  have hb : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun t ↦ Real.exp (-σ * t) * bound)) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0).mul_const bound
  apply hb.mono' (regularized_measurable σ).aestronglyMeasurable
  filter_upwards [] with t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht, regularized, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (error_bound t) (Real.exp_pos _).le
  · simp [regularized, error_eq_zero (le_of_not_gt ht), Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) ht]

lemma lseries_exp_integral {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (vonMangoldt n : ℂ)) s =
      s * ∫ t in Set.Ioi (0 : ℝ), (Chebyshev.psi (Real.exp t) : ℂ) *
        Complex.exp (-s * (t : ℂ)) := by
  rw [lseries_integral hs]
  have hi := integral_comp_exp_Ioi
    (fun x : ℝ ↦ (Chebyshev.psi x : ℂ) * (x : ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at hi
  rw [← hi]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]
  change (Real.exp t : ℂ) * ((Chebyshev.psi (Real.exp t) : ℂ) *
      Complex.exp ((t : ℂ) * -(s + 1))) = _
  rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

noncomputable def normalizedPsi (t : ℝ) : ℝ :=
  Chebyshev.psi (Real.exp t) / Real.exp t

lemma normalizedPsi_nonneg (t : ℝ) : 0 ≤ normalizedPsi t :=
  div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos t).le

lemma normalizedPsi_le (t : ℝ) : normalizedPsi t ≤ Real.log 4 + 4 := by
  rw [normalizedPsi, div_le_iff₀ (Real.exp_pos t)]
  exact Chebyshev.psi_le_const_mul_self (Real.exp_pos t).le

lemma normalizedPsi_measurable : Measurable normalizedPsi :=
  (Chebyshev.psi_mono.measurable.comp Real.measurable_exp).div Real.measurable_exp

lemma laplace_normalizedPsi_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (normalizedPsi t : ℂ))
      (Set.Ioi 0) := by
  apply (integrableOn_exp_mul_complex_Ioi (by simpa using hz) 0).mul_bdd
  · exact (Complex.continuous_ofReal.measurable.comp normalizedPsi_measurable).aestronglyMeasurable
  · exact ae_of_all _ fun t ↦ by
      simpa [Complex.norm_real, Real.norm_of_nonneg (normalizedPsi_nonneg t)] using normalizedPsi_le t

lemma laplace_normalizedPsi {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (normalizedPsi t : ℂ)) =
      LSeries (fun n : ℕ ↦ (vonMangoldt n : ℂ)) (1 + z) / (1 + z) := by
  have hz1 : 1 + z ≠ 0 := Complex.ne_zero_of_re_pos (by simpa using (show 0 < 1 + z.re by linarith))
  rw [lseries_exp_integral (by simpa using hz), mul_div_cancel_left₀ _ hz1]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [normalizedPsi, Complex.ofReal_div, Complex.ofReal_exp, ← mul_div_assoc,
    mul_comm _ (Chebyshev.psi (Real.exp t) : ℂ), mul_div_assoc, ← Complex.exp_sub]
  congr 2
  ring

lemma laplace_error {z : ℂ} (hz : 0 < z.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
      ((normalizedPsi t : ℂ) - 1)) = laplaceRemainder z := by
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (laplace_normalizedPsi_integrable hz)
      (integrableOn_exp_mul_complex_Ioi (by simpa using hz) 0),
    laplace_normalizedPsi hz, integral_exp_mul_complex_Ioi (by simpa using hz), laplaceRemainder_eq hz]
  simp

noncomputable def frequencyPoint (σ ξ : ℝ) : ℂ :=
  (σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I

@[simp] lemma frequencyPoint_re (σ ξ : ℝ) : (frequencyPoint σ ξ).re = σ := by
  simp [frequencyPoint]

lemma fourier_regularized {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    𝓕 (regularized σ) ξ = laplaceRemainder (frequencyPoint σ ξ) := by
  rw [← laplace_error (by simpa using hσ), Real.fourier_real_eq,
    ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : 0 < t
  · rw [Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht]
    simp only [regularized, error, Set.indicator_of_mem (s := Set.Ioi (0 : ℝ)) ht,
      Circle.smul_def, Complex.real_smul, smul_eq_mul, Real.fourierChar_apply,
      Complex.ofReal_exp, Complex.ofReal_sub, Complex.ofReal_one]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [frequencyPoint, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
    ring
  · rw [Set.indicator_of_notMem (s := Set.Ioi (0 : ℝ)) ht]
    simp [regularized, error_eq_zero (le_of_not_gt ht)]

noncomputable def sigma (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma sigma_pos (n : ℕ) : 0 < sigma n := by dsimp [sigma]; positivity

lemma sigma_le_one (n : ℕ) : sigma n ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

lemma sigma_tendsto : Tendsto sigma atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [one_div] using!
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop

lemma regularized_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ ↦ regularized (sigma n) t) atTop (𝓝 (error t)) := by
  simpa only [regularized, neg_zero, zero_mul, Real.exp_zero, one_smul, Function.comp_apply] using
    ((Real.continuous_exp.tendsto _).comp (sigma_tendsto.neg.mul_const t)).smul_const (error t)

lemma fourier_regularized_tendsto (ξ : ℝ) :
    Tendsto (fun n : ℕ ↦ 𝓕 (regularized (sigma n)) ξ) atTop
      (𝓝 (laplaceRemainder (frequencyPoint 0 ξ))) := by
  simp_rw [fourier_regularized (sigma_pos _)]
  apply (laplaceRemainder_continuous _ (by simp : frequencyPoint 0 ξ ∈ {z : ℂ | 0 ≤ z.re})).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact (Complex.continuous_ofReal.tendsto 0 |>.comp sigma_tendsto).add_const _
  · exact Eventually.of_forall fun n ↦ by simpa using (sigma_pos n).le

lemma fourier_regularized_locally_bounded (R : ℝ) :
    ∃ M : ℝ, ∀ n ξ, |ξ| ≤ R → ‖𝓕 (regularized (sigma n)) ξ‖ ≤ M := by
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ laplaceRemainder (frequencyPoint p.1 p.2))
      (Set.Icc 0 1 ×ˢ Set.Icc (-R) R) := by
    apply laplaceRemainder_continuous.comp
    · exact (by unfold frequencyPoint; fun_prop : Continuous (fun p : ℝ × ℝ ↦ frequencyPoint p.1 p.2)).continuousOn
    · intro p hp
      simpa using hp.1.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨M, fun n ξ hξ ↦ ?_⟩
  rw [fourier_regularized (sigma_pos n)]
  exact hM (sigma n, ξ) ⟨⟨(sigma_pos n).le, sigma_le_one n⟩, abs_le.mp hξ⟩

open scoped Convolution in
/-- Unconditional smoothed decay of the Chebyshev error, obtained by the proved
Fourier Tauberian argument, not by an assumed PNT. -/
theorem chebyshev_error_smooth_decay {k : ℝ → ℂ}
    (hk : HasCompactSupport k) (hkd : ContDiff ℝ 1 k) :
    Tendsto (error ⋆[ContinuousLinearMap.mul ℂ ℂ] k) atTop (𝓝 0) :=
  FourierTauberian.tendsto_smooth_convolution_zero
    (fun n ↦ regularized_integrable (sigma_pos n))
    (fun n ↦ regularized_bound (sigma_pos n).le)
    regularized_tendsto fourier_regularized_tendsto
    fourier_regularized_locally_bounded hk hkd


end Erdos241Research.PrimeBoundary
