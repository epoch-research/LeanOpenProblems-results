import FormalConjecturesUtil

/-! # A Fourier representation of the shifted Dirichlet series pole -/

open MeasureTheory FourierTransform Filter
open scoped Topology

namespace Erdos241

/-- The positive-frequency phase `exp (2πiyt)`. -/
noncomputable def freqPhase (y t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (y : ℂ) * (t : ℂ))

private theorem freqPhase_eq_char (y t : ℝ) : freqPhase y t = (𝐞 (t * y) : ℂ) := by
  rw [freqPhase, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- The Fourier integral of the damped exponential on the positive half-line. -/
private theorem fourier_halfLine_exp {u : ℝ} (hu : 0 < u) (t : ℝ) :
    VectorFourier.fourierIntegral 𝐞 (volume.restrict (Set.Ioi 0)) (innerₗ ℝ)
        (fun z : ℝ ↦ (Real.exp (-u * z) : ℂ)) t =
      ((u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))⁻¹ := by
  let a : ℂ := (u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ)
  have ha : (-a).re < 0 := by simpa [a, Complex.mul_re, Complex.mul_im] using hu
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  calc
    _ = ∫ z : ℝ in Set.Ioi 0, Complex.exp (-a * z) := by
      congr 1 with z
      rw [innerₗ_apply_apply, Real.inner_apply, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      dsimp only [a]
      push_cast
      ring
    _ = _ := by
      simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, one_div, a]
        using integral_exp_mul_complex_Ioi ha 0

/-- Pairing the pole with a modulated integrable function gives a damped half-line
integral of its shifted Fourier transform. -/
theorem fourier_pole (Φ : ℝ → ℂ) (hΦ : Integrable Φ) (y u : ℝ) (hu : 0 < u) :
    (∫ t : ℝ, freqPhase y t * Φ t * ((u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))⁻¹) =
      ∫ z : ℝ in Set.Ioi 0, (Real.exp (-u * z) : ℂ) * (𝓕 Φ) (z - y) := by
  let g (t : ℝ) : ℂ := 𝐞 (t * y) • Φ t
  have hg : Integrable g := by
    simpa only [g, Real.inner_apply, mul_neg, neg_neg] using
      (Real.fourierIntegral_convergent_iff (f := Φ) (-y)).2 hΦ
  have hshift (z : ℝ) : 𝓕 g z = 𝓕 Φ (z - y) := by
    rw [Real.fourier_real_eq, Real.fourier_real_eq]
    congr 1 with t
    rw [show -(t * (z - y)) = -(t * z) + t * y by ring, AddChar.map_add_eq_mul, mul_smul]
  have hd : IntegrableOn (fun z : ℝ ↦ (Real.exp (-u * z) : ℂ)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).ofReal
  have hswap : (∫ t : ℝ, ((u : ℂ) + 2 * Real.pi * Complex.I * (t : ℂ))⁻¹ * g t) =
      ∫ z : ℝ in Set.Ioi 0, (Real.exp (-u * z) : ℂ) * 𝓕 g z := by
    simpa only [ContinuousLinearMap.mul_apply', flip_innerₗ, fourier_halfLine_exp hu] using!
      VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := innerₗ ℝ)
        (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner hd hg
  simp_rw [hshift] at hswap
  simpa only [freqPhase_eq_char, g, Circle.smul_def, smul_eq_mul, mul_comm] using hswap

/-- As the damping parameter tends to zero from above, the half-line integral
converges to the undamped one when the Fourier transform is integrable. -/
theorem pole_tendsto (Φ : ℝ → ℂ) (hF : Integrable (𝓕 Φ)) (y : ℝ) :
    Tendsto (fun u : ℝ ↦ ∫ z : ℝ in Set.Ioi 0, (Real.exp (-u * z) : ℂ) * (𝓕 Φ) (z - y))
      (𝓝[>] 0) (𝓝 (∫ z : ℝ in Set.Ioi 0, (𝓕 Φ) (z - y))) := by
  have hg : IntegrableOn (fun z : ℝ ↦ (𝓕 Φ) (z - y)) (Set.Ioi 0) :=
    (hF.comp_sub_right y).integrableOn
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hg.norm ?_
  · filter_upwards with u
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.1
  · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) hz.le))
  · filter_upwards with z
    have h : ContinuousWithinAt (fun u : ℝ ↦ (Real.exp (-u * z) : ℂ) * (𝓕 Φ) (z - y))
        (Set.Ioi 0) 0 := by fun_prop
    simpa only [neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] using h.tendsto

end Erdos241
