import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Fourier smoothing at a continuous Laplace boundary

This file develops the analytic (not arithmetic) smoothing step in a bounded
Tauberian argument. All integrals on a half-line use `(0, ∞)`; the endpoint is
irrelevant for Lebesgue integration. No prime-number theorem is assumed.
-/

noncomputable section

open Filter MeasureTheory Set Complex
open scoped Topology FourierTransform

namespace Tauberian

/-- The one-sided Laplace integral. -/
def laplace (b : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-z * t) * b t

/-- A bounded measurable function has an absolutely convergent Laplace integral
in the open right half-plane. -/
lemma integrable_laplace {b : ℝ → ℂ} {C : ℝ} {z : ℂ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C) (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * t) * b t) (Ioi 0) :=
  (integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa) 0).mul_bdd
    hb.restrict (ae_of_all _ hbound)


/-- Exponential damping, with extension by zero to the negative half-line. -/
def damped (b : ℝ → ℂ) (σ : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (fun t ↦ (Real.exp (-σ * t) : ℂ) * b t)

lemma integrable_damped {b : ℝ → ℂ} {C σ : ℝ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C) (hσ : 0 < σ) :
    Integrable (damped b σ) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
  have he : IntegrableOn (fun t : ℝ ↦ (Real.exp (-σ * t) : ℂ)) (Ioi 0) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg] using
      integrableOn_exp_mul_complex_Ioi (a := -(σ : ℂ)) (by simpa) 0
  exact he.mul_bdd hb.restrict (ae_of_all _ hbound)

lemma fourier_damped (b : ℝ → ℂ) (σ ξ : ℝ) :
    𝓕 (damped b σ) ξ = laplace b ((σ : ℂ) + 2 * Real.pi * ξ * I) := by
  rw [Real.fourier_real_eq, laplace, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [damped, indicator_of_mem ht, Circle.smul_def, smul_eq_mul,
      Real.fourierChar_apply, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_ofNat]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · simp [damped, indicator_of_notMem ht]

lemma fourier_modulate (φ : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun ξ ↦ 𝐞 (x * ξ) • φ ξ) t = 𝓕 φ (t - x) := by
  simp only [Real.fourier_real_eq, ← mul_smul, ← AddChar.map_add_eq_mul]
  congr 1
  ext ξ
  congr 2
  ring

lemma integrable_modulate {φ : ℝ → ℂ} (hφ : Integrable φ) (x : ℝ) :
    Integrable (fun ξ ↦ 𝐞 (x * ξ) • φ ξ) := by
  simpa only [RCLike.inner_apply, conj_trivial, neg_mul, neg_neg]
    using (Real.fourierIntegral_convergent_iff (-x)).mpr hφ

/-- Fourier interchange before removing exponential damping. -/
lemma damped_smoothing_eq {b φ : ℝ → ℂ} {C σ : ℝ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C) (hσ : 0 < σ)
    (hφ : Integrable φ) (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), (Real.exp (-σ * t) : ℂ) * b t * 𝓕 φ (t - x)) =
      𝓕 (fun ξ : ℝ ↦ laplace b ((σ : ℂ) + 2 * Real.pi * ξ * I) * φ ξ) (-x) := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner
    (integrable_damped hb hbound hσ) (integrable_modulate hφ x)
  rw [show (innerₗ ℝ).flip = innerₗ ℝ from by ext; rfl] at h
  change (∫ ξ, 𝓕 (damped b σ) ξ • (𝐞 (x * ξ) • φ ξ)) =
    ∫ t, damped b σ t • 𝓕 (fun ξ ↦ 𝐞 (x * ξ) • φ ξ) t at h
  simp only [fourier_modulate, smul_eq_mul] at h
  rw [← integral_indicator measurableSet_Ioi]
  calc
    _ = ∫ t, damped b σ t * 𝓕 φ (t - x) := by
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : t ∈ Ioi (0 : ℝ) <;> simp [damped, ht]
    _ = ∫ ξ, 𝓕 (damped b σ) ξ * (𝐞 (x * ξ) • φ ξ) := h.symm
    _ = _ := by
      simp_rw [fourier_damped]
      simp only [Real.fourier_real_eq, Circle.smul_def, smul_eq_mul,
        mul_neg, neg_neg]
      apply integral_congr_ae
      filter_upwards with ξ
      rw [mul_comm ξ x]
      ring

/-- Removing the damping against an arbitrary `L¹` test function. -/
lemma tendsto_damped_smoothing {b k : ℝ → ℂ} {C : ℝ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C)
    (hk : Integrable k) (x : ℝ) :
    Tendsto (fun σ : ℝ ↦
      ∫ t in Ioi (0 : ℝ), (Real.exp (-σ * t) : ℂ) * b t * k (t - x))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi (0 : ℝ), b t * k (t - x))) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ C * ‖k (t - x)‖)
  · filter_upwards with σ
    exact ((Continuous.aestronglyMeasurable (by fun_prop)).mul hb.restrict).mul
      (hk.comp_sub_right x).aestronglyMeasurable.restrict
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
    have he : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      Real.exp (-σ * t) * ‖b t‖ * ‖k (t - x)‖ ≤
          1 * ‖b t‖ * ‖k (t - x)‖ := by gcongr
      _ ≤ C * ‖k (t - x)‖ := by simpa using
        mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg (k (t - x)))
  · exact ((hk.comp_sub_right x).norm.const_mul C).integrableOn
  · filter_upwards with t
    have h : Continuous (fun σ : ℝ ↦
        (Real.exp (-σ * t) : ℂ) * b t * k (t - x)) := by fun_prop
    simpa using (h.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- A continuous half-plane function is uniformly bounded on the compact rectangle
needed to remove the damping on a compact frequency support. -/
lemma boundary_rectangle_bound {F : ℂ → ℂ} {φ : ℝ → ℂ}
    (hF : ContinuousOn F {z | 0 ≤ z.re}) (hc : HasCompactSupport φ) :
    ∃ M : ℝ, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ tsupport φ,
      ‖F ((σ : ℂ) + 2 * Real.pi * ξ * I)‖ ≤ M := by
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + 2 * Real.pi * p.2 * I))
      (Icc (0 : ℝ) 1 ×ˢ tsupport φ) := by
    apply hF.comp (by fun_prop)
    intro p hp
    simpa using hp.1.1
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hc.isCompact).exists_bound_of_continuousOn hcont
  exact ⟨M, fun σ hσ ξ hξ ↦ hM (σ, ξ) ⟨hσ, hξ⟩⟩

/-- Continuity of a half-plane function along every horizontal approach to its boundary. -/
lemma tendsto_boundary {F : ℂ → ℂ} (hF : ContinuousOn F {z | 0 ≤ z.re}) (ξ : ℝ) :
    Tendsto (fun σ : ℝ ↦ F ((σ : ℂ) + 2 * Real.pi * ξ * I))
      (𝓝[>] 0) (𝓝 (F (2 * Real.pi * ξ * I))) := by
  apply (hF (2 * Real.pi * ξ * I) (by simp)).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using
      (((continuous_ofReal.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).add_const
        (2 * Real.pi * ξ * I))
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    simpa using hσ.le

/-- Frequency-side dominated convergence on a compact support. -/
lemma tendsto_boundary_fourier {F : ℂ → ℂ} {φ : ℝ → ℂ}
    (hF : ContinuousOn F {z | 0 ≤ z.re}) (hφ : Integrable φ)
    (hc : HasCompactSupport φ) (x : ℝ) :
    Tendsto (fun σ : ℝ ↦
      𝓕 (fun ξ : ℝ ↦ F ((σ : ℂ) + 2 * Real.pi * ξ * I) * φ ξ) (-x))
      (𝓝[>] 0) (𝓝 (𝓕 (fun ξ : ℝ ↦ F (2 * Real.pi * ξ * I) * φ ξ) (-x))) := by
  obtain ⟨M, hM⟩ := boundary_rectangle_bound hF hc
  simp only [Real.fourier_real_eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ M * ‖φ ξ‖)
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hcont : Continuous (fun ξ : ℝ ↦ F ((σ : ℂ) + 2 * Real.pi * ξ * I)) := by
      apply hF.comp_continuous (by fun_prop)
      intro ξ
      simpa using hσ.le
    exact (Continuous.aestronglyMeasurable (by fun_prop)).smul
      (hcont.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with σ (hσ : 0 < σ) hσ1
    filter_upwards with ξ
    rw [Circle.norm_smul, norm_mul]
    by_cases hξ : ξ ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (hM σ ⟨hσ.le, hσ1.le⟩ ξ hξ) (norm_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hξ]
  · exact hφ.norm.const_mul M
  · filter_upwards with ξ
    exact (tendsto_const_nhds.smul ((tendsto_boundary hF ξ).mul_const (φ ξ)))

/-- The boundary Fourier identity. This is the main analytic step: it is obtained
by Fourier interchange at positive real part and dominated convergence on both sides. -/
theorem smoothing_eq_boundary_fourier {b φ : ℝ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C)
    (hF : ContinuousOn F {z | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → laplace b z = F z)
    (hφ : Integrable φ) (hc : HasCompactSupport φ) (hφF : Integrable (𝓕 φ))
    (x : ℝ) :
    (∫ t in Ioi (0 : ℝ), b t * 𝓕 φ (t - x)) =
      𝓕 (fun ξ : ℝ ↦ F (2 * Real.pi * ξ * I) * φ ξ) (-x) := by
  apply tendsto_nhds_unique (tendsto_damped_smoothing hb hbound hφF x)
  apply (tendsto_boundary_fourier hF hφ hc x).congr'
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [damped_smoothing_eq hb hbound hσ hφ x]
  apply congrArg (fun f : ℝ → ℂ ↦ 𝓕 f (-x))
  funext ξ
  rw [hLap _ (by simpa using hσ)]

/-- Band-limited smoothing tends to zero at infinity, assuming only boundedness
and a continuous Laplace boundary. The conclusion follows from the proved boundary
identity and the Riemann--Lebesgue lemma, not from an assumed Tauberian theorem. -/
theorem tendsto_smoothing_zero {b φ : ℝ → ℂ} {F : ℂ → ℂ} {C : ℝ}
    (hb : AEStronglyMeasurable b) (hbound : ∀ t, ‖b t‖ ≤ C)
    (hF : ContinuousOn F {z | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → laplace b z = F z)
    (hφ : Integrable φ) (hc : HasCompactSupport φ) (hφF : Integrable (𝓕 φ)) :
    Tendsto (fun x : ℝ ↦ ∫ t in Ioi (0 : ℝ), b t * 𝓕 φ (t - x))
      atTop (𝓝 0) := by
  simp_rw [smoothing_eq_boundary_fourier hb hbound hF hLap hφ hc hφF]
  exact ((Real.zero_at_infty_fourier _).mono_left atBot_le_cocompact).comp
    tendsto_neg_atTop_atBot

end Tauberian
