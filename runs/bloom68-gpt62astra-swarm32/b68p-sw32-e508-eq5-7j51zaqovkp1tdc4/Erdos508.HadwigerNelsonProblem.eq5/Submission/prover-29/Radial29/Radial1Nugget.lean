import Submission.Radial29.Radial1Hankel
import Submission.Radial29.RadialStar23
import Submission.Radial29.OfPlaneSplit6

/-! # A radial Gram kernel with a singular real-axis coefficient is a nugget

There is no hypothesis on the value at the origin. The plane representation
application produces a continuous off-diagonal representative, not necessarily
one with the original value at zero.
-/

namespace Radial1

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- If `F` is a radial Gram profile on the plane and `F |t|` is the coefficient
of a singular vector of a real-line action, `F` vanishes at every positive radius.
Only `v`, not `w`, must be singular. No scalar mean is an input. -/
theorem radial_nugget_of_singular_coeff (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖)
    (ρ : Rep ℝ K) (v w : K) (hAxis : ∀ t : ℝ, F |t| = inner ℝ (ρ.op t v) w)
    (hv : ∀ y : K, Continuous (fun t : ℝ => ρ.op t y) → inner ℝ v y = 0)
    (r : ℝ) (hr : 0 < r) : F r = 0 := by
  obtain ⟨e⟩ := AffineInt12.exists_covExt
  exact Radial23.radial_nugget_of_tests e.toMean V F hG
    (sqrt_poly_cancel e V F hG ρ v w hAxis hv) r hr

/-- Diagonal specialization with the exact argument order of
`Radial6.hnOfRadialNugget`. -/
theorem radial_nugget [CompleteSpace H] (V : ℂ → H) (F : ℝ → ℝ)
    (hG : ∀ x y : ℂ, inner ℝ (V x) (V y) = F ‖x - y‖)
    (ρ : Rep ℝ H) (s : H) (hAxis : ∀ t : ℝ, F |t| = inner ℝ (ρ.op t s) s)
    (hs : ∀ w : H, Continuous (fun t : ℝ => ρ.op t w) → inner ℝ s w = 0)
    (r : ℝ) (hr : 0 < r) : F r = 0 :=
  radial_nugget_of_singular_coeff V F hG ρ s s hAxis hs r hr

/-- The plane split, now with no nugget premise. -/
theorem continuous_radial_off_zero [CompleteSpace H] (π : Rep ℂ H)
    (R : Circle → H ≃ₗᵢ[ℝ] H)
    (hRT : ∀ a z w, R a (π.op z w) = π.op ((a : ℂ) * z) (R a w))
    (v : H) (hvR : ∀ a, R a v = v) :
    ∃ F : ℝ → ℝ, Continuous F ∧ ∀ z : ℂ, z ≠ 0 → inner ℝ (π.op z v) v = F ‖z‖ :=
  Radial6.ofPlaneSplit π R hRT (Radial6.hnOfRadialNugget π R hRT radial_nugget) v hvR

end Radial1
