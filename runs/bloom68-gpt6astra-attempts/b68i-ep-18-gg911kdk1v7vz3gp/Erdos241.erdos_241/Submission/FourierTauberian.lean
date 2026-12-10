import Mathlib

set_option autoImplicit false

/-!
# A compact-frequency Tauberian step

Standalone research for Erdős 241. This file does not import the specification,
postulate a prime-number theorem, or assert the final prime-interval conclusion.
The theorem below is a general Fourier/DCT lemma: bounded integrable approximants
whose Fourier transforms have locally bounded pointwise limits determine the
pairings against band-limited tests, and those pairings vanish under translation.
-/

namespace Erdos241Research.FourierTauberian

open Filter MeasureTheory
open scoped Topology FourierTransform

lemma fourier_modulate (φ : ℝ → ℂ) (T t : ℝ) :
    𝓕 (fun ξ : ℝ ↦ Real.fourierChar (ξ * T) • φ ξ) t = 𝓕 φ (t - T) := by
  simp only [Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards [] with ξ
  rw [← mul_smul, ← AddChar.map_add_eq_mul]
  congr 2
  ring

lemma integrable_modulate {φ : ℝ → ℂ} (hφ : Integrable φ) (T : ℝ) :
    Integrable (fun ξ : ℝ ↦ Real.fourierChar (ξ * T) • φ ξ) := by
  simpa only [Real.fourierIntegral_convergent_iff, real_inner_comm, RCLike.inner_apply,
    conj_trivial, neg_mul, mul_neg, neg_neg, mul_comm] using
    (Real.fourierIntegral_convergent_iff (-T)).mpr hφ

lemma fourier_pairing {u φ : ℝ → ℂ} (hu : Integrable u) (hφ : Integrable φ) :
    (∫ ξ : ℝ, 𝓕 u ξ * φ ξ) = ∫ t : ℝ, u t * 𝓕 φ t := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) Real.continuous_fourierChar
    continuous_inner hu hφ

/-- The exact boundary pairing. All convergence and domination hypotheses are
explicit. In applications `u n t = exp (-σₙ t) * h t` on `t ≥ 0`, where `σₙ ↓ 0`.
The compact-frequency bound comes from continuity of the Laplace boundary
function on compact rectangles. -/
theorem boundary_pairing
    {u : ℕ → ℝ → ℂ} {h g φ : ℝ → ℂ} {C R M : ℝ}
    (hu : ∀ n, Integrable (u n))
    (hub : ∀ n t, ‖u n t‖ ≤ C)
    (hulim : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (h t)))
    (hglim : ∀ ξ, Tendsto (fun n ↦ 𝓕 (u n) ξ) atTop (𝓝 (g ξ)))
    (hgb : ∀ n ξ, |ξ| ≤ R → ‖𝓕 (u n) ξ‖ ≤ M)
    (hφ : Integrable φ) (hFφ : Integrable (𝓕 φ))
    (hsupp : ∀ ξ, R < |ξ| → φ ξ = 0) (T : ℝ) :
    (∫ t : ℝ, h t * 𝓕 φ (t - T)) =
      𝓕 (fun ξ : ℝ ↦ g ξ * φ ξ) (-T) := by
  let φT : ℝ → ℂ := fun ξ ↦ Real.fourierChar (ξ * T) • φ ξ
  have hφT : Integrable φT := integrable_modulate hφ T
  have hleft : Tendsto (fun n ↦ ∫ t : ℝ, u n t * 𝓕 φ (t - T)) atTop
      (𝓝 (∫ t : ℝ, h t * 𝓕 φ (t - T))) := by
    apply tendsto_integral_of_dominated_convergence (fun t ↦ C * ‖𝓕 φ (t - T)‖)
    · intro n
      exact (hu n).aestronglyMeasurable.mul
        (hFφ.comp_sub_right T).aestronglyMeasurable
    · exact (hFφ.comp_sub_right T).norm.const_mul C
    · intro n
      filter_upwards [] with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hub n t) (norm_nonneg _)
    · filter_upwards [] with t
      exact (hulim t).mul_const _
  have hright : Tendsto (fun n ↦ ∫ ξ : ℝ, 𝓕 (u n) ξ * φT ξ) atTop
      (𝓝 (∫ ξ : ℝ, g ξ * φT ξ)) := by
    apply tendsto_integral_of_dominated_convergence (fun ξ ↦ |M| * ‖φ ξ‖)
    · intro n
      exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ (hu n)).aestronglyMeasurable.mul hφT.aestronglyMeasurable
    · exact hφ.norm.const_mul |M|
    · intro n
      filter_upwards [] with ξ
      by_cases hξ : |ξ| ≤ R
      · simp only [φT, norm_mul, Circle.norm_smul]
        exact mul_le_mul_of_nonneg_right ((hgb n ξ hξ).trans (le_abs_self M))
          (norm_nonneg _)
      · simp [φT, hsupp ξ (lt_of_not_ge hξ)]
    · filter_upwards [] with ξ
      exact (hglim ξ).mul_const _
  have heq (n : ℕ) :
      (∫ ξ : ℝ, 𝓕 (u n) ξ * φT ξ) = ∫ t : ℝ, u n t * 𝓕 φ (t - T) := by
    rw [fourier_pairing (hu n) hφT]
    simp only [φT, fourier_modulate]
  have hid := tendsto_nhds_unique hleft (hright.congr fun n ↦ heq n)
  rw [hid, Real.fourier_real_eq]
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [φT, mul_neg, neg_neg, Circle.smul_def, smul_eq_mul]
  ring

/-- A weak Tauberian conclusion for every integrable band-limited test.
This proves decay of smoothed translates, not pointwise decay of `h`. -/
theorem tendsto_bandlimited_pairing
    {u : ℕ → ℝ → ℂ} {h g φ : ℝ → ℂ} {C R M : ℝ}
    (hu : ∀ n, Integrable (u n))
    (hub : ∀ n t, ‖u n t‖ ≤ C)
    (hulim : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (h t)))
    (hglim : ∀ ξ, Tendsto (fun n ↦ 𝓕 (u n) ξ) atTop (𝓝 (g ξ)))
    (hgb : ∀ n ξ, |ξ| ≤ R → ‖𝓕 (u n) ξ‖ ≤ M)
    (hφ : Integrable φ) (hFφ : Integrable (𝓕 φ))
    (hsupp : ∀ ξ, R < |ξ| → φ ξ = 0) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ, h t * 𝓕 φ (t - T)) atTop (𝓝 0) := by
  simp_rw [boundary_pairing hu hub hulim hglim hgb hφ hFφ hsupp]
  exact (Real.zero_at_infty_fourier (fun ξ : ℝ ↦ g ξ * φ ξ)).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)


end Erdos241Research.FourierTauberian
