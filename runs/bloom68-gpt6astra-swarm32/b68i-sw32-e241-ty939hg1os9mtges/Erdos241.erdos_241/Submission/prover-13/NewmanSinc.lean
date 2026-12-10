import Submission.NewmanHelpers
import Submission.PrimeGapKernel
import Mathlib.Analysis.Fourier.Convolution

/-! Positive sinc-square kernels are compact-frequency test functions. -/

open Filter MeasureTheory
open scoped Topology FourierTransform NNReal Convolution

noncomputable section
namespace Newman

private def box (c : ℝ) : ℝ → ℂ :=
  (Set.Icc (-c) c).indicator (fun _ ↦ (2 * (c : ℂ))⁻¹)

private lemma box_integrable (c : ℝ) : Integrable (box c) := by
  unfold box
  exact (integrableOn_const (μ := volume) (C := (2 * (c : ℂ))⁻¹) (hs := isCompact_Icc.measure_ne_top)).integrable_indicator measurableSet_Icc

private lemma box_hasCompactSupport (c : ℝ) : HasCompactSupport (box c) := by
  apply HasCompactSupport.intro (K := Set.Icc (-c) c) isCompact_Icc
  exact fun x hx ↦ Set.indicator_of_notMem hx _

private lemma fourier_box {c : ℝ} (hc : 0 < c) (t : ℝ) :
    𝓕 (box c) t = Real.sinc (2 * Real.pi * c * t) := by
  rw [Real.fourier_real_eq]
  change (∫ x : ℝ, 𝐞 (-(x * t)) • box c x) = _
  have heq : (fun x : ℝ ↦ 𝐞 (-(x * t)) • box c x) =
      (Set.Icc (-c) c).indicator (fun x ↦ 𝐞 (-(x * t)) • (2 * (c : ℂ))⁻¹) := by
    funext x
    by_cases hx : x ∈ Set.Icc (-c) c <;> simp [box, hx]
  rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -c ≤ c)]
  simp_rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
  rw [intervalIntegral.integral_mul_const]
  have harg : (fun x : ℝ ↦ Complex.exp ((2 * Real.pi * -(x * t) : ℝ) * Complex.I)) =
      fun x : ℝ ↦ Complex.exp ((x * (-2 * Real.pi * t) : ℝ) * Complex.I) := by
    funext x
    congr 3
    ring
  rw [harg, PrimeGapResearch.integral_exp_eq_sinc]
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hx : c * (-2 * Real.pi * t) = -(2 * Real.pi * c * t) := by ring
  rw [hx, Real.sinc_neg]
  field_simp

lemma exists_sinc_sq_frequency {R : ℝ} (hR : 0 < R) :
    ∃ φ : ℝ → ℂ, Integrable φ ∧ HasCompactSupport φ ∧
      ∀ t : ℝ, 𝓕 φ t = (Real.sinc (R * t) ^ 2 : ℝ) := by
  let c := R / (2 * Real.pi)
  have hc : 0 < c := div_pos hR (by positivity)
  let φ := box c ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] box c
  refine ⟨φ, (box_integrable c).integrable_convolution _ (box_integrable c),
    (box_hasCompactSupport c).convolution _ (box_hasCompactSupport c), ?_⟩
  intro t
  rw [show 𝓕 φ t = 𝓕 (box c) t * 𝓕 (box c) t from
    Real.fourier_mul_convolution_eq (box_integrable c) (box_integrable c) t,
    fourier_box hc, ← pow_two, ← Complex.ofReal_pow]
  congr 2
  dsimp [c]
  field_simp

theorem tendsto_sinc_sq_of_laplace_boundary
    {g : ℝ → ℂ} {G : ℂ → ℂ} {C R : ℝ}
    (hR : 0 < R)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C)
    (hGc : ContinuousOn G {s : ℂ | 0 ≤ s.re})
    (hGeq : ∀ s : ℂ, 0 < s.re → laplace g s = G s) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ in Set.Ioi 0,
      g t * (Real.sinc (R * (t - T)) ^ 2 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, hφcs, heq⟩ := exists_sinc_sq_frequency hR
  have hφhat : Integrable (𝓕 φ) := by
    simp_rw [show 𝓕 φ = fun t : ℝ ↦ ((Real.sinc (R * t) ^ 2 : ℝ) : ℂ) from funext heq]
    exact (PrimeGapResearch.integrable_sinc_sq.comp_mul_left' hR.ne').ofReal
  have h := tendsto_pairing_of_laplace_boundary hgm hbound hGc hGeq hφ hφhat hφcs
  simpa only [heq] using h

theorem tendsto_sincKernel_of_laplace_boundary
    {g : ℝ → ℂ} {G : ℂ → ℂ} {C R : ℝ}
    (hR : 0 < R)
    (hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)))
    (hbound : ∀ t : ℝ, 0 < t → ‖g t‖ ≤ C)
    (hGc : ContinuousOn G {s : ℂ | 0 ≤ s.re})
    (hGeq : ∀ s : ℂ, 0 < s.re → laplace g s = G s) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ in Set.Ioi 0,
      g t * PrimeGapResearch.sincKernel R (t - T)) atTop (𝓝 0) := by
  have h := (tendsto_sinc_sq_of_laplace_boundary hR hgm hbound hGc hGeq).mul_const
    ((R / PrimeGapResearch.sincSqMass : ℝ) : ℂ)
  simp only [zero_mul] at h
  apply h.congr
  intro T
  rw [← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [PrimeGapResearch.sincKernel, Complex.ofReal_mul]
  ring

end Newman
