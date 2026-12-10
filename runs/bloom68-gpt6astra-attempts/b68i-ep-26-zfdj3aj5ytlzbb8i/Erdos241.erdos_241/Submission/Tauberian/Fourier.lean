import Submission.Tauberian.Laplace

/-!
# Compact-frequency smoothing from a continuous Laplace boundary

The bounded function in this file is not assumed integrable.  Exponential
damping makes it integrable; compact frequency support then permits passage to
the boundary.  The final limit uses the Riemann--Lebesgue lemma.
-/

noncomputable section

namespace Erdos241.Tauberian

open Filter MeasureTheory
open scoped Topology FourierTransform

/-- Imaginary frequency with Mathlib's Fourier normalization. -/
def frequency (u : ℝ) : ℂ := (2 * Real.pi * u : ℝ) * Complex.I

/-- A character of the real additive group. -/
def phase (u t : ℝ) : ℂ := Complex.exp (frequency u * t)

@[simp] lemma frequency_re (u : ℝ) : (frequency u).re = 0 := by
  simp [frequency]

@[simp] lemma norm_phase (u t : ℝ) : ‖phase u t‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

lemma phase_add (u s t : ℝ) : phase u (s + t) = phase u s * phase u t := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma fourier_eq_phase (f : ℝ → ℂ) (t : ℝ) :
    𝓕 f t = ∫ u : ℝ, phase u (-t) * f u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [phase, frequency, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg]
  congr 2
  push_cast
  ring

lemma fourierInv_eq_phase (f : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ f t = ∫ u : ℝ, phase u t * f u := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_eq_phase, neg_neg]

/-- Exponential damping, applied to a function supported on the positive half-line. -/
def damped (g : ℝ → ℂ) (σ : ℝ) (t : ℝ) : ℂ :=
  g t * Complex.exp (-(σ : ℂ) * t)

lemma damped_measurable {g : ℝ → ℂ} (hg : Measurable g) (σ : ℝ) :
    Measurable (damped g σ) := by
  apply hg.mul
  fun_prop

lemma damped_norm_le {g : ℝ → ℂ} {C : ℝ} (hC : ∀ t, ‖g t‖ ≤ C)
    (hg0 : ∀ t ≤ 0, g t = 0) {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    ‖damped g σ t‖ ≤ C := by
  by_cases ht : t ≤ 0
  · simpa [damped, hg0 t ht] using (norm_nonneg (g 0)).trans (hC 0)
  · have hexp : ‖Complex.exp (-(σ : ℂ) * t)‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (le_of_not_ge ht)
    calc
      ‖damped g σ t‖ = ‖g t‖ * ‖Complex.exp (-(σ : ℂ) * t)‖ := norm_mul _ _
      _ ≤ ‖g t‖ * 1 := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ ≤ C := by simpa using hC t

lemma damped_integrable {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (hg0 : ∀ t ≤ 0, g t = 0) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (damped g σ) := by
  have he : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using hσ) 0
  have hi : IntegrableOn (damped g σ) (Set.Ioi 0) :=
    he.bdd_mul hg.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hC)
  have hid : (Set.Ioi (0 : ℝ)).indicator (damped g σ) = damped g σ := by
    ext t
    by_cases ht : 0 < t
    · exact Set.indicator_of_mem (show t ∈ Set.Ioi (0 : ℝ) from ht) _
    · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht),
        damped, hg0 t (not_lt.mp ht)]
  rw [← hid]
  exact hi.integrable_indicator measurableSet_Ioi

/-- Removing damping against an arbitrary integrable physical-space test function. -/
theorem tendsto_integral_damped_mul {g k : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (hg0 : ∀ t ≤ 0, g t = 0) (hk : Integrable k) :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, damped g σ t * k t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, g t * k t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * ‖k t‖)
  · filter_upwards [] with σ
    exact (damped_measurable hg σ).aestronglyMeasurable.mul hk.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    filter_upwards [] with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (damped_norm_le hC hg0 hσ.le t) (norm_nonneg _)
  · exact hk.norm.const_mul C
  · filter_upwards [] with t
    have h : Continuous (fun σ : ℝ ↦ damped g σ t * k t) := by
      dsimp [damped]
      fun_prop
    simpa [damped] using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

/-- Fubini's identity for an integrable function and a Fourier test. -/
lemma integral_mul_fourier_shift {f φ : ℝ → ℂ} (hf : Integrable f) (hφ : Integrable φ) (T : ℝ) :
    (∫ t : ℝ, f t * 𝓕 φ (t - T)) =
      ∫ u : ℝ, (∫ t : ℝ, f t * phase u (-t)) * phase u T * φ u := by
  simp_rw [fourier_eq_phase, ← integral_const_mul]
  rw [integral_integral_swap]
  · apply integral_congr_ae
    filter_upwards [] with u
    rw [← integral_mul_const, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [show -(t - T) = -t + T by ring, phase_add]
    ring
  · apply (hf.norm.mul_prod hφ.norm).mono
    · apply AEStronglyMeasurable.mul hf.aestronglyMeasurable.comp_fst
      apply AEStronglyMeasurable.mul _ hφ.aestronglyMeasurable.comp_snd
      apply Continuous.aestronglyMeasurable
      dsimp [phase, frequency]
      fun_prop
    · filter_upwards [] with p
      simp [Function.uncurry, norm_mul]

/-- The damped Fourier pairing is a compact-frequency integral of the Laplace transform. -/
lemma integral_damped_fourier_shift {g φ : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (hg0 : ∀ t ≤ 0, g t = 0) {H : ℂ → ℂ}
    (hH : ∀ z : ℂ, 0 < z.re → (∫ t : ℝ, g t * Complex.exp (-z * t)) = H z)
    (hφ : Integrable φ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    (∫ t : ℝ, damped g σ t * 𝓕 φ (t - T)) =
      ∫ u : ℝ, H ((σ : ℂ) + frequency u) * phase u T * φ u := by
  rw [integral_mul_fourier_shift (damped_integrable hg hC hg0 hσ) hφ T]
  apply integral_congr_ae
  filter_upwards [] with u
  congr 2
  rw [← hH _ (by simpa using hσ)]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [damped, phase, Complex.ofReal_neg, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- Compact frequency support is exactly what is needed for continuity at the
Laplace boundary; no growth assumption in the imaginary direction is used. -/
lemma continuousOn_boundary_pairing {H : ℂ → ℂ}
    (hH : ContinuousOn H {z | 0 ≤ z.re}) {φ : ℝ → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) (T : ℝ) :
    ContinuousOn
      (fun σ : ℝ ↦ ∫ u : ℝ, H ((σ : ℂ) + frequency u) * phase u T * φ u)
      (Set.Ici 0) := by
  apply continuousOn_integral_of_compact_support hφc
  · apply ContinuousOn.mul _ (hφ.comp continuous_snd).continuousOn
    apply ContinuousOn.mul _ (show Continuous (fun p : ℝ × ℝ ↦ phase p.2 T) by
      dsimp [phase, frequency]; fun_prop).continuousOn
    apply hH.comp (show Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + frequency p.2) by
      dsimp [frequency]; fun_prop).continuousOn
    intro p hp
    simpa using hp.1
  · intro σ u _ hu
    simp [image_eq_zero_of_notMem_tsupport hu]

/-- The boundary-convolution identity for a bounded half-line function. -/
theorem boundary_fourier_identity {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (hg0 : ∀ t ≤ 0, g t = 0) {H : ℂ → ℂ}
    (hHc : ContinuousOn H {z | 0 ≤ z.re})
    (hH : ∀ z : ℂ, 0 < z.re → (∫ t : ℝ, g t * Complex.exp (-z * t)) = H z)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφF : Integrable (𝓕 φ)) (T : ℝ) :
    (∫ t : ℝ, g t * 𝓕 φ (t - T)) =
      ∫ u : ℝ, H (frequency u) * phase u T * φ u := by
  have hp := tendsto_integral_damped_mul hg hC hg0 (hφF.comp_sub_right T)
  have hq := (continuousOn_boundary_pairing hHc hφ hφc T 0 (by simp)).mono
    Set.Ioi_subset_Ici_self
  change Tendsto _ (𝓝[>] (0 : ℝ)) _ at hq
  dsimp only at hq
  simp only [Complex.ofReal_zero, zero_add] at hq
  apply tendsto_nhds_unique hp
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  exact (integral_damped_fourier_shift hg hC hg0 hH
    (hφ.integrable_of_hasCompactSupport hφc) hσ T).symm

/-- The Tauberian smoothing conclusion, proved without any assumption of an
undamped integrable remainder. -/
theorem boundary_fourier_tendsto {g : ℝ → ℂ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ t, ‖g t‖ ≤ C) (hg0 : ∀ t ≤ 0, g t = 0) {H : ℂ → ℂ}
    (hHc : ContinuousOn H {z | 0 ≤ z.re})
    (hH : ∀ z : ℂ, 0 < z.re → (∫ t : ℝ, g t * Complex.exp (-z * t)) = H z)
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφF : Integrable (𝓕 φ)) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ, g t * 𝓕 φ (t - T)) atTop (𝓝 0) := by
  have hr := (Real.zero_at_infty_fourier (fun u : ℝ ↦ H (frequency u) * φ u)).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  apply hr.congr'
  filter_upwards [] with T
  rw [boundary_fourier_identity hg hC hg0 hHc hH hφ hφc hφF T]
  dsimp only [Function.comp_apply]
  rw [fourier_eq_phase, neg_neg]
  apply integral_congr_ae
  filter_upwards [] with u
  ring

/-- The boundary smoothing conclusion specialized to the exact summatory remainder
appearing in bounded Wiener--Ikehara. -/
theorem summatory_boundary_fourier_tendsto {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : ∀ x : ℝ, 0 ≤ x → summatory a x ≤ C * x) {G : ℂ → ℂ}
    (hGc : ContinuousOn G {s | 1 ≤ s.re})
    (hG : ∀ s : ℂ, 1 < s.re →
      G s = LSeries (fun n ↦ (a n : ℂ)) s - 1 / (s - 1))
    {φ : ℝ → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφF : Integrable (𝓕 φ)) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ, logRemainder a t * 𝓕 φ (t - T)) atTop (𝓝 0) :=
  boundary_fourier_tendsto (logRemainder_measurable ha) (logRemainder_norm_le ha hC)
    (fun _ ht ↦ logRemainder_eq_zero ht) (laplaceBoundary_continuousOn hGc)
    (fun _ hz ↦ summatory_laplace_remainder ha hC hG hz) hφ hφc hφF

end Erdos241.Tauberian
