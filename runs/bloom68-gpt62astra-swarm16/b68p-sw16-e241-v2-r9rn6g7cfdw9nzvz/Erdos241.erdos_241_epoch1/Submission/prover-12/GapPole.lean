import FormalConjecturesUtil

/-!
# Boundary value of a simple pole against a Schwartz function

We use Mathlib's Fourier normalization with phase `-2πity`. For positive `σ`, the
Fourier transform of the exponential weight on `[-u, ∞)` gives the pole kernel.
-/

open Filter MeasureTheory FourierTransform SchwartzMap Set
open scoped Real Topology

namespace GapPole

private lemma integrable_weight (u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun y : ℝ ↦ Complex.exp (↑(-σ * (y + u)) : ℂ)) (Ici (-u)) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have h := integrableOn_exp_mul_complex_Ioi (a := -(σ : ℂ)) (by simpa using hσ) (-u)
  refine (h.const_mul (Complex.exp (-(σ : ℂ) * u))).congr ?_
  filter_upwards with y
  rw [← Complex.exp_add]
  push_cast
  ring_nf

private lemma fourier_weight (u : ℝ) {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    VectorFourier.fourierIntegral Real.fourierChar (volume.restrict (Ici (-u))) (innerₗ ℝ)
        (fun y : ℝ ↦ Complex.exp (↑(-σ * (y + u)) : ℂ)) t =
      Complex.exp (2 * π * Complex.I * t * u) / ((σ : ℂ) + 2 * π * Complex.I * t) := by
  let z : ℂ := (σ : ℂ) + 2 * π * Complex.I * t
  have hz : (-z).re < 0 := by simpa [z, Complex.mul_re, Complex.mul_im] using hσ
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul, integral_Ici_eq_integral_Ioi]
  calc
    _ = ∫ y : ℝ in Ioi (-u), Complex.exp (-(σ : ℂ) * u) * Complex.exp (-z * y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp only [smul_eq_mul, ← Complex.exp_add, innerₗ_apply_apply, Real.inner_apply]
      congr 1
      dsimp only [z]
      push_cast
      ring
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_complex_Ioi hz, Complex.ofReal_neg,
        neg_mul_neg, neg_div_neg_eq, ← mul_div_assoc, ← Complex.exp_add]
      dsimp only [z]
      congr 2
      ring

/-- For `σ > 0` the pole integral equals an exponentially weighted Fourier tail. -/
theorem integral_pole_eq (g : 𝓢(ℝ, ℂ)) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ t : ℝ, Complex.exp (2 * π * Complex.I * t * u) * g t /
        ((σ : ℂ) + 2 * π * Complex.I * t)) =
      ∫ y : ℝ in Ici (-u), Complex.exp (↑(-σ * (y + u)) : ℂ) * 𝓕 g y := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (ν := volume) (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner (integrable_weight u hσ) g.integrable
  have hF (y : ℝ) : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
      (g : ℝ → ℂ) y = 𝓕 g y := rfl
  simpa only [fourier_weight u hσ, smul_eq_mul, flip_innerₗ, hF, div_mul_eq_mul_div] using h

/-- The boundary value as `σ` decreases to zero is the unweighted Fourier tail. -/
theorem tendsto_integral_pole (g : 𝓢(ℝ, ℂ)) (u : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, Complex.exp (2 * π * Complex.I * t * u) * g t /
        ((σ : ℂ) + 2 * π * Complex.I * t)) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ in Ici (-u), 𝓕 g y)) := by
  have h : Tendsto (fun σ : ℝ ↦ ∫ y : ℝ in Ici (-u),
      Complex.exp (↑(-σ * (y + u)) : ℂ) * 𝓕 g y) (𝓝[>] 0)
      (𝓝 (∫ y : ℝ in Ici (-u), 𝓕 g y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y : ℝ ↦ ‖𝓕 g y‖)
    · exact Eventually.of_forall fun σ ↦ (by fun_prop : Continuous
          (fun y : ℝ ↦ Complex.exp (↑(-σ * (y + u)) : ℂ) * 𝓕 g y)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ici (-u)) measurableSet_Ici] with y hy
      have h₁ : 0 ≤ y + u := by have := mem_Ici.mp hy; linarith
      have h₂ : -σ * (y + u) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) h₁
      rw [norm_mul, Complex.norm_exp, Complex.ofReal_re]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr h₂)
    · exact (𝓕 g).integrable.norm.integrableOn
    · filter_upwards with y
      have hc : Continuous (fun σ : ℝ ↦ Complex.exp (↑(-σ * (y + u)) : ℂ) * 𝓕 g y) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (integral_pole_eq g u hσ).symm

/-- As the half-line expands to cover the real line, Fourier inversion identifies the
limit of its integral with the value of the original function at zero. -/
theorem tendsto_integral_fourier_tail (g : 𝓢(ℝ, ℂ)) :
    Tendsto (fun u : ℝ ↦ ∫ y : ℝ in Ici (-u), 𝓕 g y) atTop (𝓝 (g 0)) := by
  have hfull : (∫ y : ℝ, 𝓕 g y) = g 0 := calc
    _ = 𝓕⁻ (𝓕 g) (0 : ℝ) := by rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]; simp
    _ = g 0 := by rw [fourierInv_fourier_eq]
  rw [← hfull]
  exact (aecover_Ici (μ := volume) tendsto_neg_atTop_atBot).integral_tendsto_of_countably_generated
    (𝓕 g).integrable

end GapPole
