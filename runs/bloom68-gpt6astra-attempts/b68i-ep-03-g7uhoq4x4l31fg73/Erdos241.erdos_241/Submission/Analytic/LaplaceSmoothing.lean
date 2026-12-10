import FormalConjecturesUtil

/-! Bounded Laplace-boundary smoothing. Independent of all Submission files. -/

open MeasureTheory Filter Set Complex
open scoped Topology FourierTransform Real

namespace Erdos241.Analytic

/-- The inverse Fourier transform vanishes at positive infinity. -/
theorem tendsto_fourierInv_atTop (f : ℝ → ℂ) :
    Tendsto (FourierTransform.fourierInv f) atTop (𝓝 0) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact (Real.zero_at_infty_fourier _).mono_left atTop_le_cocompact

/-- Fourier Fubini with an integrable physical function and integrable frequency window. -/
theorem integral_mul_fourierInv_sub {f φ : ℝ → ℂ}
    (hf : Integrable f) (hφ : Integrable φ) (t : ℝ) :
    (∫ u : ℝ, f u * FourierTransform.fourierInv φ (t - u)) =
      FourierTransform.fourierInv (fun ξ ↦ φ ξ * FourierTransform.fourier f ξ) t := by
  let g : ℝ → ℂ := fun ξ ↦ 𝐞 (ξ * t) • φ ξ
  have hg : Integrable g := by
    simpa [g, mul_comm] using (Real.fourierIntegral_convergent_iff (-t)).2 hφ
  have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  have hgt (u : ℝ) : FourierTransform.fourier g u =
      FourierTransform.fourierInv φ (t - u) := by
    simp only [Real.fourier_eq, Real.fourierInv_eq, g, smul_smul, ← AddChar.map_add_eq_mul]
    congr 1
    ext ξ
    congr 2
    simp only [inner, star_trivial, RCLike.re_to_real]
    ring_nf
  have hL : (innerₗ ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  rw [hL] at hflip
  change (∫ ξ : ℝ, FourierTransform.fourier f ξ • g ξ) =
    (∫ u : ℝ, f u • FourierTransform.fourier g u) at hflip
  calc
    _ = ∫ u : ℝ, f u • FourierTransform.fourier g u := by simp only [hgt, smul_eq_mul]
    _ = ∫ ξ : ℝ, FourierTransform.fourier f ξ • g ξ := hflip.symm
    _ = _ := by
      simp only [Real.fourierInv_eq, g, Circle.smul_def, smul_eq_mul]
      congr 1
      ext ξ
      simp only [inner, star_trivial, RCLike.re_to_real]
      ring_nf

/-- The point in the closed right half-plane corresponding to a Fourier frequency. -/
noncomputable def laplacePoint (σ ξ : ℝ) : ℂ :=
  (σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I

@[simp] theorem laplacePoint_re (σ ξ : ℝ) : (laplacePoint σ ξ).re = σ := by
  simp [laplacePoint]

/-- Exponential damping of the one-sided physical function. -/
noncomputable def laplaceDamp (b : ℝ → ℂ) (σ u : ℝ) : ℂ :=
  b u * Complex.exp (-(σ : ℂ) * (u : ℂ))

theorem norm_laplaceDamp_le {b : ℝ → ℂ} {C σ : ℝ}
    (hC : ∀ u, ‖b u‖ ≤ C) (hb0 : ∀ u < 0, b u = 0) (hσ : 0 ≤ σ) (u : ℝ) :
    ‖laplaceDamp b σ u‖ ≤ C := by
  by_cases hu : 0 ≤ u
  · have he : ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, neg_zero, mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) hu
    calc
      ‖laplaceDamp b σ u‖ = ‖b u‖ * ‖Complex.exp (-(σ : ℂ) * (u : ℂ))‖ := norm_mul _ _
      _ ≤ ‖b u‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ ≤ C := by simpa using hC u
  · simp only [laplaceDamp, hb0 u (lt_of_not_ge hu), zero_mul, norm_zero]
    exact (norm_nonneg (b 0)).trans (hC 0)

theorem integrable_laplaceDamp {b : ℝ → ℂ} {C σ : ℝ}
    (hb : AEStronglyMeasurable b) (hC : ∀ u, ‖b u‖ ≤ C)
    (hb0 : ∀ u < 0, b u = 0) (hσ : 0 < σ) : Integrable (laplaceDamp b σ) := by
  have he : IntegrableOn (fun u : ℝ ↦ Complex.exp (-(σ : ℂ) * (u : ℂ))) (Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi).mpr
    exact integrableOn_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hσ) 0
  have hi := (he.integrable_indicator measurableSet_Ici).bdd_mul hb (Eventually.of_forall hC)
  convert hi using 1
  ext u
  by_cases hu : 0 ≤ u
  · simp [laplaceDamp, hu]
  · simp [laplaceDamp, hu, hb0 u (lt_of_not_ge hu)]

theorem fourier_laplaceDamp {b : ℝ → ℂ} {G : ℂ → ℂ}
    (hG : ∀ z : ℂ, 0 < z.re → G z = ∫ u : ℝ, b u * Complex.exp (-z * (u : ℂ)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    FourierTransform.fourier (laplaceDamp b σ) ξ = G (laplacePoint σ ξ) := by
  rw [hG _ (by simpa using hσ), Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards with u
  simp only [laplaceDamp, smul_eq_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  simp only [laplacePoint, inner, star_trivial, RCLike.re_to_real,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring_nf

/-- Abel damping can be removed in an integrable smoothing kernel. -/
theorem tendsto_integral_laplaceDamp_mul {b K : ℝ → ℂ} {C : ℝ}
    (hb : AEStronglyMeasurable b) (hC : ∀ u, ‖b u‖ ≤ C)
    (hb0 : ∀ u < 0, b u = 0) (hK : Integrable K) (t : ℝ) :
    Tendsto (fun σ : ℝ ↦ ∫ u : ℝ, laplaceDamp b σ u * K (t - u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, b u * K (t - u))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u ↦ C * ‖K (t - u)‖)
  · filter_upwards with σ
    exact (hb.mul (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (hK.comp_sub_left t).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    filter_upwards with u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_laplaceDamp_le hC hb0 hσ.le u) (norm_nonneg _)
  · exact (hK.comp_sub_left t).norm.const_mul C
  · filter_upwards with u
    have hlim : Tendsto (fun σ : ℝ ↦ laplaceDamp b σ u * K (t - u))
        (𝓝 0) (𝓝 (laplaceDamp b 0 u * K (t - u))) := by
      apply Continuous.tendsto
      dsimp [laplaceDamp]
      fun_prop
    simpa [laplaceDamp] using hlim.mono_left nhdsWithin_le_nhds

/-- Compact frequency support makes the boundary integral continuous down to Re z = 0. -/
theorem continuousOn_spectralIntegral {G : ℂ → ℂ} {φ : ℝ → ℂ}
    (hG : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (t : ℝ) :
    ContinuousOn (fun σ : ℝ ↦ FourierTransform.fourierInv
      (fun ξ ↦ φ ξ * G (laplacePoint σ ξ)) t) (Ici 0) := by
  simp only [Real.fourierInv_eq, Circle.smul_def, smul_eq_mul]
  apply continuousOn_integral_of_compact_support hφc.isCompact
  · apply ContinuousOn.mul
    · have hc : Continuous (fun p : ℝ × ℝ ↦ (𝐞 (inner ℝ p.2 t) : ℂ)) := by
        fun_prop
      exact hc.continuousOn
    · apply ContinuousOn.mul
      · exact (hφ.comp continuous_snd).continuousOn
      · apply hG.comp (show ContinuousOn (fun p : ℝ × ℝ ↦ laplacePoint p.1 p.2)
            (Ici 0 ×ˢ univ) from (by unfold laplacePoint; fun_prop))
        intro p hp
        simpa using hp.1
  · intro σ ξ hσ hξ
    simp [image_eq_zero_of_notMem_tsupport hξ]

/-- The boundary spectrum is genuinely integrable: no undefined-integral convention is needed. -/
theorem integrable_boundary_spectrum {G : ℂ → ℂ} {φ : ℝ → ℂ}
    (hG : ContinuousOn G {z : ℂ | 0 ≤ z.re}) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun ξ : ℝ ↦ φ ξ * G (laplacePoint 0 ξ)) := by
  have hc : Continuous (fun ξ : ℝ ↦ G (laplacePoint 0 ξ)) :=
    hG.comp_continuous (by unfold laplacePoint; fun_prop) (by simp)
  exact (hφ.mul hc).integrable_of_hasCompactSupport hφc.mul_right

/-- Bounded measurable functions can be smoothed by any integrable kernel. -/
theorem integrable_mul_kernel_sub {b K : ℝ → ℂ}
    (hb : AEStronglyMeasurable b) (hbdd : ∃ C : ℝ, ∀ u, ‖b u‖ ≤ C)
    (hK : Integrable K) (t : ℝ) : Integrable (fun u : ℝ ↦ b u * K (t - u)) := by
  obtain ⟨C, hC⟩ := hbdd
  exact (hK.comp_sub_left t).bdd_mul hb (Eventually.of_forall hC)

/-- The convolution is the inverse Fourier transform of the continuous boundary spectrum.
The proof uses only a bounded, measurable, one-sided function, not an assumed boundary
Laplace integral or a Tauberian conclusion. -/
theorem integral_mul_eq_fourierInv_boundary {b K φ : ℝ → ℂ} {G : ℂ → ℂ}
    (hb : AEStronglyMeasurable b) (hbdd : ∃ C : ℝ, ∀ u, ‖b u‖ ≤ C)
    (hb0 : ∀ u < 0, b u = 0)
    (hG : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → G z = ∫ u : ℝ, b u * Complex.exp (-z * (u : ℂ)))
    (hK : Integrable K) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hKφ : K = FourierTransform.fourierInv φ) (t : ℝ) :
    (∫ u : ℝ, b u * K (t - u)) =
      FourierTransform.fourierInv (fun ξ ↦ φ ξ * G (laplacePoint 0 ξ)) t := by
  obtain ⟨C, hC⟩ := hbdd
  have hp := tendsto_integral_laplaceDamp_mul hb hC hb0 hK t
  have hs : Tendsto (fun σ : ℝ ↦ FourierTransform.fourierInv
      (fun ξ ↦ φ ξ * G (laplacePoint σ ξ)) t) (𝓝[>] 0)
      (𝓝 (FourierTransform.fourierInv (fun ξ ↦ φ ξ * G (laplacePoint 0 ξ)) t)) :=
    ((continuousOn_spectralIntegral hG hφ hφc t) 0 (by simp)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have heq : (fun σ : ℝ ↦ ∫ u : ℝ, laplaceDamp b σ u * K (t - u)) =ᶠ[𝓝[>] 0]
      (fun σ : ℝ ↦ FourierTransform.fourierInv (fun ξ ↦ φ ξ * G (laplacePoint σ ξ)) t) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [hKφ, integral_mul_fourierInv_sub (integrable_laplaceDamp hb hC hb0 hσ)
      (hφ.integrable_of_hasCompactSupport hφc)]
    simp only [fourier_laplaceDamp hLap hσ]
  exact tendsto_nhds_unique hp (hs.congr' heq.symm)

/-- Bounded Wiener–Ikehara smoothing: a continuous Laplace boundary on the entire
imaginary axis forces every integrable, compact-frequency smoothing to vanish at +∞. -/
theorem tendsto_integral_mul_of_laplace_boundary {b K φ : ℝ → ℂ} {G : ℂ → ℂ}
    (hb : AEStronglyMeasurable b) (hbdd : ∃ C : ℝ, ∀ u, ‖b u‖ ≤ C)
    (hb0 : ∀ u < 0, b u = 0)
    (hG : ContinuousOn G {z : ℂ | 0 ≤ z.re})
    (hLap : ∀ z : ℂ, 0 < z.re → G z = ∫ u : ℝ, b u * Complex.exp (-z * (u : ℂ)))
    (hK : Integrable K) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hKφ : K = FourierTransform.fourierInv φ) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, b u * K (t - u)) atTop (𝓝 0) := by
  apply (tendsto_fourierInv_atTop (fun ξ ↦ φ ξ * G (laplacePoint 0 ξ))).congr'
  exact Eventually.of_forall fun t ↦
    (integral_mul_eq_fourierInv_boundary hb hbdd hb0 hG hLap hK hφ hφc hKφ t).symm


end Erdos241.Analytic
