import Submission.LipschitzTauberian

set_option autoImplicit false

/-! # Bounded Fourier Tauberian theorem for compactly supported smooth averages

The conclusion is decay after convolution with any compactly supported C¹
kernel. It does not require the original bounded function to be continuous.
-/

namespace Erdos241Research.FourierTauberian

open Filter MeasureTheory
open scoped Topology FourierTransform Convolution NNReal

lemma norm_convolution_le {h k : ℝ → ℂ} {C : ℝ}
    (hb : ∀ t, ‖h t‖ ≤ C) (hk : Integrable k) (T : ℝ) :
    ‖(h ⋆[ContinuousLinearMap.mul ℂ ℂ] k) T‖ ≤ C * ∫ t : ℝ, ‖k t‖ := by
  change ‖∫ t : ℝ, h t * k (T - t)‖ ≤ _
  calc
    _ ≤ ∫ t : ℝ, C * ‖k (T - t)‖ := by
      apply norm_integral_le_of_norm_le ((hk.comp_sub_left T).norm.const_mul C)
      filter_upwards [] with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self (fun t : ℝ ↦ ‖k t‖)]

lemma lipschitz_convolution_of_bounded {h k : ℝ → ℂ} {C : ℝ}
    (hh : AEStronglyMeasurable h) (hb : ∀ t, ‖h t‖ ≤ C)
    (hk : HasCompactSupport k) (hkd : ContDiff ℝ 1 k) :
    ∃ L : ℝ≥0, LipschitzWith L (h ⋆[ContinuousLinearMap.mul ℂ ℂ] k) := by
  have hlocal : LocallyIntegrable h := (locallyIntegrable_const C).mono hh
    (ae_of_all _ fun t ↦ (hb t).trans (le_abs_self C))
  have hd (T : ℝ) : HasDerivAt (h ⋆[ContinuousLinearMap.mul ℂ ℂ] k)
      ((h ⋆[ContinuousLinearMap.mul ℂ ℂ] deriv k) T) T := by
    exact hk.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) hlocal hkd T
  have hki : Integrable (deriv k) :=
    (hkd.continuous_deriv le_rfl).integrable_of_hasCompactSupport hk.deriv
  let B : ℝ := C * ∫ t : ℝ, ‖deriv k t‖
  have hB : 0 ≤ B := mul_nonneg ((norm_nonneg (h 0)).trans (hb 0))
    (integral_nonneg fun t ↦ norm_nonneg _)
  refine ⟨⟨B, hB⟩, lipschitzWith_of_nnnorm_deriv_le (fun T ↦ (hd T).differentiableAt) ?_⟩
  intro T
  change ‖deriv (h ⋆[ContinuousLinearMap.mul ℂ ℂ] k) T‖ ≤ B
  rw [(hd T).deriv]
  exact norm_convolution_le hb hki T

/-- The compact-frequency Fourier hypotheses force every compact C¹ average of
a bounded limit function to tend to zero. This is the weak Tauberian theorem
needed for monotone summatory functions. -/
theorem tendsto_smooth_convolution_zero
    {u : ℕ → ℝ → ℂ} {h g k : ℝ → ℂ} {C : ℝ}
    (hu : ∀ n, Integrable (u n)) (hub : ∀ n t, ‖u n t‖ ≤ C)
    (hulim : ∀ t, Tendsto (fun n ↦ u n t) atTop (𝓝 (h t)))
    (hglim : ∀ ξ, Tendsto (fun n ↦ 𝓕 (u n) ξ) atTop (𝓝 (g ξ)))
    (hgb : ∀ R : ℝ, ∃ M : ℝ, ∀ n ξ, |ξ| ≤ R → ‖𝓕 (u n) ξ‖ ≤ M)
    (hk : HasCompactSupport k) (hkd : ContDiff ℝ 1 k) :
    Tendsto (h ⋆[ContinuousLinearMap.mul ℂ ℂ] k) atTop (𝓝 0) := by
  have hb (t : ℝ) : ‖h t‖ ≤ C :=
    le_of_tendsto (hulim t).norm (Eventually.of_forall fun n ↦ hub n t)
  have hh : AEStronglyMeasurable h := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hu n).aestronglyMeasurable) (ae_of_all _ hulim)
  have hki : Integrable k := hkd.continuous.integrable_of_hasCompactSupport hk
  obtain ⟨L, hL⟩ := lipschitz_convolution_of_bounded hh hb hk hkd
  apply tendsto_zero_of_lipschitz_of_bandlimited hL (norm_convolution_le hb hki)
  intro φ R hφ hFφ hsupp
  let U : ℕ → ℝ → ℂ := fun n ↦ u n ⋆[ContinuousLinearMap.mul ℂ ℂ] k
  have hUi (n : ℕ) : Integrable (U n) :=
    (hu n).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hki
  have hUb (n : ℕ) (T : ℝ) : ‖U n T‖ ≤ C * ∫ t : ℝ, ‖k t‖ :=
    norm_convolution_le (hub n) hki T
  have hUlim (T : ℝ) : Tendsto (fun n ↦ U n T) atTop
      (𝓝 ((h ⋆[ContinuousLinearMap.mul ℂ ℂ] k) T)) := by
    apply tendsto_integral_of_dominated_convergence (fun t ↦ C * ‖k (T - t)‖)
    · intro n
      exact (hu n).aestronglyMeasurable.mul (hki.comp_sub_left T).aestronglyMeasurable
    · exact (hki.comp_sub_left T).norm.const_mul C
    · intro n
      filter_upwards [] with t
      rw [ContinuousLinearMap.mul_apply', norm_mul]
      exact mul_le_mul_of_nonneg_right (hub n t) (norm_nonneg _)
    · exact ae_of_all _ fun t ↦ (hulim t).mul_const _
  have hFU (n : ℕ) (ξ : ℝ) : 𝓕 (U n) ξ = 𝓕 (u n) ξ * 𝓕 k ξ :=
    Real.fourier_mul_convolution_eq (hu n) hki ξ
  have hGUlim (ξ : ℝ) : Tendsto (fun n ↦ 𝓕 (U n) ξ) atTop (𝓝 (g ξ * 𝓕 k ξ)) := by
    simp_rw [hFU]
    exact (hglim ξ).mul_const _
  obtain ⟨M, hM⟩ := hgb R
  have hGUbound (n : ℕ) (ξ : ℝ) (hξ : |ξ| ≤ R) :
      ‖𝓕 (U n) ξ‖ ≤ |M| * ∫ t : ℝ, ‖k t‖ := by
    rw [hFU, norm_mul]
    apply mul_le_mul ((hM n ξ hξ).trans (le_abs_self M)) ?_ (norm_nonneg _) (abs_nonneg M)
    exact VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
      (innerₗ ℝ) k ξ
  exact tendsto_bandlimited_pairing hUi hUb hUlim hGUlim hGUbound hφ hFφ hsupp


end Erdos241Research.FourierTauberian
