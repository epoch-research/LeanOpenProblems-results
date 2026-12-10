import Submission.HNSix.SmoothingPolynomial
import Submission.HNSix.SmoothingExistence
import Submission.HNSix.SmoothingPlane

/-! Local Banach volume and polynomial smoothing of singular coefficients.

* `LocalVolume.standard`: one concrete choice, with `standard_integral` on integrable tests.
* `LocalVolume.smooth_affine`, `LocalVolume.smooth_poly`: one parameter, any compact continuous weight.
* `LocalVolume.smooth_plane_compact`: two parameters, arbitrary compact continuous weight.
* `LocalVolume.smooth_plane`: tensor-weight version in the curried iterated integral notation.
-/
noncomputable section
namespace HNSix.LocalVolume
open Set MeasureTheory

/-- A single, unconditionally available choice of translation-invariant local Banach volume. -/
def standard : HNSix.LocalVolume := VolumeConstruction.exists_integrable_volume.choose

theorem standard_integral {f : ℝ → ℝ} (hf : HNSix.BoxFn f) (hi : Integrable f) :
    standard.L f = ∫ x, f x := VolumeConstruction.exists_integrable_volume.choose_spec f hf hi

variable (Λ : HNSix.LocalVolume)

theorem mono₂ {F G : ℝ → ℝ → ℝ} (hF : HNSix.BoxFn₂ F) (hG : HNSix.BoxFn₂ G)
    (H : ∀ x y, F x y ≤ G x y) : Λ.L₂ F ≤ Λ.L₂ G :=
  Λ.mono (hF.outer Λ) (hG.outer Λ) (fun y => Λ.mono (hF.section_x y) (hG.section_x y) (fun x => H x y))

/-- Fubini is used here only for the *ordinary* integral of a continuous compact test. -/
theorem integral₂_volume {F : ℝ → ℝ → ℝ} (hf : Continuous F.uncurry) (hK : HasCompactSupport F.uncurry) :
    Λ.L₂ F = ∫ p : ℝ × ℝ, F p.1 p.2 :=
  (Λ.integral₂ hf hK).trans (integral_prod_symm F.uncurry (hf.integrable_of_hasCompactSupport hK)).symm

/-- A nonnegative continuous weight of mass one, with its *closed* support in any
prescribed nonempty open interval. -/
theorem exists_interval_bump (a b : ℝ) (hab : a < b) :
    ∃ w : ℝ → ℝ, Continuous w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ioo a b ∧
      (∀ x, 0 ≤ w x) ∧ (∫ x, w x) = 1 ∧ Λ.L w = 1 := by
  let f : ContDiffBump ((a+b)/2) := ⟨(b-a)/8,(b-a)/4,by linarith,by linarith⟩
  refine ⟨f.normed volume,f.continuous_normed,f.hasCompactSupport_normed,?_,f.nonneg_normed,
          f.integral_normed,(Λ.integral f.continuous_normed f.hasCompactSupport_normed).trans f.integral_normed⟩
  rw [f.tsupport_normed_eq,Real.closedBall_eq_Icc]
  rintro x ⟨h₁,h₂⟩; dsimp [f] at h₁ h₂
  exact ⟨by linarith,by linarith⟩

end HNSix.LocalVolume
