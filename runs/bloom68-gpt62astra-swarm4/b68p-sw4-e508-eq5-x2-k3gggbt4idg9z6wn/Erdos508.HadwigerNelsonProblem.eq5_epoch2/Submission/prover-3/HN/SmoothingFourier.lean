import Submission.HN.Plancherel
import Submission.HN.SmoothingCircle
import Submission.HN.SmoothingRadial

/-! # Global `Ḣ^{1/2}` estimate for a circular mean

First compute the squared-increment integral by pointwise Plancherel at each
translation, then use Tonelli and the integrated character increment bound.
The only circle-specific decay input is `hb` in `globalEnergy_circ_le`.
-/

namespace HN.Smoothing
open MeasureTheory Real FourierTransform
open scoped FourierTransform ENNReal RealInnerProductSpace

/-- The global squared Gagliardo seminorm in translation coordinates. Division
is in `ℝ` before taking `ofReal`, so the harmless `t = 0` value is zero. -/
noncomputable def globalEnergy (g : Plane → ℂ) : ℝ≥0∞ :=
  ∫⁻ t : Plane, ∫⁻ x : Plane, ENNReal.ofReal (‖g (x+t) - g x‖^2 / ‖t‖^3)

private lemma fourier_increment {g : Plane → ℂ} (h₁ : Integrable g) (t ξ : Plane) :
    𝓕 (fun x ↦ g (x+t) - g x) ξ = ((𝐞 (inner ℝ t ξ) : ℂ) - 1) * 𝓕 g ξ := by
  have ht : Integrable (fun x ↦ g (x+t)) :=
    (measurePreserving_add_right volume t).integrable_comp_of_integrable h₁
  calc
    _ = 𝓕 (fun x ↦ g (x+t)) ξ - 𝓕 g ξ := by
      simp only [Real.fourier_eq, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr ht)
        ((Real.fourierIntegral_convergent_iff ξ).mpr h₁)
    _ = _ := by rw [fourier_shift]; ring

private lemma increment_identity {g : Plane → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) (t : Plane) :
    (∫⁻ x : Plane, ENNReal.ofReal (‖g (x+t) - g x‖^2 / ‖t‖^3)) =
    ∫⁻ ξ : Plane, phaseKernel t ξ * ENNReal.ofReal (‖𝓕 g ξ‖^2) := by
  let d := fun x ↦ g (x+t) - g x
  have hd₁ : Integrable d := ((measurePreserving_add_right volume t).integrable_comp_of_integrable h₁).sub h₁
  have hd₂ : MemLp d 2 := (h₂.comp_measurePreserving (measurePreserving_add_right volume t)).sub h₂
  let B := ENNReal.ofReal ((‖t‖ ^ 3)⁻¹)
  have hB : B ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ = (∫⁻ x, ENNReal.ofReal (‖d x‖^2)) * B := by
      simp only [d, B, div_eq_mul_inv, ENNReal.ofReal_mul' (inv_nonneg.mpr (pow_nonneg (norm_nonneg t) 3)),
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = (∫⁻ ξ, ENNReal.ofReal (‖𝓕 d ξ‖^2)) * B := by rw [lintegral_norm_sq_fourier hd₁ hd₂]
    _ = ∫⁻ ξ, ENNReal.ofReal (‖𝓕 d ξ‖^2) * B := (lintegral_mul_const' _ _ hB).symm
    _ = _ := by
      apply lintegral_congr
      intro ξ
      rw [show 𝓕 d ξ = _ from fourier_increment h₁ t ξ, norm_mul, mul_pow, phaseKernel, div_eq_mul_inv]
      dsimp only [B]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring

/-- The increment multiplier formula for any `L¹ ∩ L²` function (no continuity assumed). -/
theorem globalEnergy_fourier {g : Plane → ℂ} (h₁ : Integrable g) (h₂ : MemLp g 2) :
    globalEnergy g = ∫⁻ ξ : Plane, (∫⁻ t : Plane, phaseKernel t ξ) * ENNReal.ofReal (‖𝓕 g ξ‖^2) := by
  have hm := (continuous_fourier_integral h₁).measurable
  simp_rw [globalEnergy, increment_identity h₁ h₂]
  rw [lintegral_lintegral_swap]
  · simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  · exact (measurable_phaseKernel.mul ((hm.comp measurable_snd).norm.pow_const 2).ennreal_ofReal).aemeasurable

lemma memLp_two_of_integrable_bounded {f : Plane → ℂ} (h₁ : Integrable f) (hb : ∀ x, ‖f x‖ ≤ 1) :
    MemLp f 2 := by
  apply (memLp_two_iff_integrable_sq_norm h₁.aestronglyMeasurable).mpr
  apply h₁.norm.mono' (h₁.aestronglyMeasurable.norm.pow 2)
  exact .of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb x)

/-- Uniform-in-radius `H^(1/2)` smoothing. A bounded integrable input (in
particular a measurable shell cutoff) needs no smooth approximation. -/
theorem globalEnergy_circ_le {C R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hb : ∀ ξ : Plane, R * ‖ξ‖ * ‖circleSymbol R ξ‖^2 ≤ C)
    {f : Plane → ℂ} (hm : Measurable f) (h₁ : Integrable f) (hf : ∀ x, ‖f x‖ ≤ 1) :
    globalEnergy (circ f R) ≤ ENNReal.ofReal (radialConstant * C / R) *
      ∫⁻ x : Plane, ENNReal.ofReal (‖f x‖^2) := by
  have hi := integrable_circ hm h₁ R
  rw [globalEnergy_fourier hi (memLp_two_of_integrable_bounded hi (norm_circ_le_one hf R))]
  calc
    _ ≤ ∫⁻ ξ : Plane, ENNReal.ofReal (radialConstant * C / R) * ENNReal.ofReal (‖𝓕 f ξ‖^2) := by
      apply lintegral_mono
      intro ξ
      dsimp only
      refine (mul_le_mul_of_nonneg_right (phaseKernel_bound ξ) zero_le).trans ?_
      rw [fourier_circ hm h₁, norm_mul, mul_pow,
        ← ENNReal.ofReal_mul (mul_nonneg radialConstant_pos.le (norm_nonneg _)),
        ← ENNReal.ofReal_mul (div_nonneg (mul_nonneg radialConstant_pos.le hC) hR.le)]
      apply ENNReal.ofReal_le_ofReal
      have hle : ‖ξ‖ * ‖circleSymbol R ξ‖^2 ≤ C / R := by
        apply (le_div_iff₀ hR).mpr
        simpa only [mul_left_comm, mul_assoc, mul_comm] using hb ξ
      calc
        _ = (radialConstant * (‖ξ‖ * ‖circleSymbol R ξ‖^2)) * ‖𝓕 f ξ‖^2 := by ring
        _ ≤ (radialConstant * (C/R)) * ‖𝓕 f ξ‖^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle radialConstant_pos.le) (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                    lintegral_norm_sq_fourier h₁ (memLp_two_of_integrable_bounded h₁ hf)]

end HN.Smoothing
