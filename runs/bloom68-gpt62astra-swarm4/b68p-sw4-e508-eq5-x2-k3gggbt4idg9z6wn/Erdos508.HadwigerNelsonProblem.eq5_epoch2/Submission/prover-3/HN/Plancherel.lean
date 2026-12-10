import Submission.HN.Circle

/-! # Pointwise Plancherel for integrable square-integrable functions on the plane

The pointwise Fourier integral is identified with the `Lp` Fourier transform by
pairing both with smooth compactly supported test functions. -/

namespace HN.Smoothing
open MeasureTheory Real FourierTransform SchwartzMap
open scoped FourierTransform SchwartzMap Topology ENNReal RealInnerProductSpace

lemma continuous_fourier_integral {f : Plane → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L := innerₗ Plane) continuous_fourierChar
    continuous_inner hf

/-- On `L¹ ∩ L²` the ordinary Fourier integral represents the isometric `L²` transform. -/
theorem fourier_toLp_ae {f : Plane → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (fun x : Plane ↦ (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume (α := Plane))) x) =ᵐ[volume] 𝓕 f := by
  let u := h₂.toLp f
  have test (s : 𝓢(Plane, ℂ)) :
      ∫ x, s x • (𝓕 u) x = ∫ x, s x • (𝓕 f) x := by
    calc
      _ = Lp.toTemperedDistribution (𝓕 u) s := by simp
      _ = (𝓕 (Lp.toTemperedDistribution u)) s := by rw [Lp.fourier_toTemperedDistribution_eq]
      _ = ∫ x, (𝓕 s) x • u x := by simp
      _ = ∫ x, (𝓕 s) x • f x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [show u x = f x from hx]
      _ = _ := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane)
          continuous_fourierChar continuous_inner s.integrable h₁
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num))
    ((continuous_fourier_integral h₁).locallyIntegrable)
  intro g hgs hgc
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hs := Complex.ofRealCLM.contDiff.comp hgs
  simpa using test (hc.toSchwartzMap hs)

lemma lintegral_norm_sq_eq_enorm_toLp_sq {f : Plane → ℂ} (h : MemLp f 2) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)) = ‖h.toLp f‖ₑ ^ 2 := by
  rw [Lp.enorm_toLp]
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]
  have h := (eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := volume) (p := 2) (by norm_num)).symm
  norm_num [ENNReal.rpow_two] at h
  exact h

/-- Squared-norm form of Plancherel, using nonnegative integrals. -/
theorem lintegral_norm_sq_fourier {f : Plane → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    (∫⁻ ξ, ENNReal.ofReal (‖𝓕 f ξ‖ ^ 2)) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  let v := 𝓕 (h₂.toLp f)
  calc
    _ = ∫⁻ ξ, ENNReal.ofReal (‖v ξ‖ ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards [fourier_toLp_ae h₁ h₂] with ξ he
      rw [show v ξ = 𝓕 f ξ from he]
    _ = ‖v‖ₑ ^ 2 := by simpa using lintegral_norm_sq_eq_enorm_toLp_sq (Lp.memLp v)
    _ = _ := by
      rw [lintegral_norm_sq_eq_enorm_toLp_sq h₂]
      simp [v, ← ofReal_norm, Lp.norm_fourier_eq]

end HN.Smoothing
