import Submission.HullCert
import Submission.TorusNormCert
import Submission.TorusApprox
import Submission.PaletteUApprox

/-! # Four-neighbor torus in strictly convex position -/

namespace Torus97
open Erdos97Palette
open scoped EuclideanGeometry

/-- The common-root conditions close each of the four independent 8-cycles.
The coordinates from these cycles can be enclosed by the rational hull data. -/
theorem witness_of_poles (a : Fin 3 → ℂ)
    (ha : ∀ r, ‖a r - poleApprox r‖ ≤ 1/10^245)
    (hr : ∀ r, (p0 eps vs).eval (a r) = 1) :
    ∃ A : Finset ℝ², A.Nonempty ∧ EuclideanGeometry.ConvexIndep A ∧
      ∀ z ∈ A, ∃ r : ℝ, 0 < r ∧ (A.filter fun q => dist z q = r).card ≥ 4 := by
  obtain ⟨x, hx, hu, hm⟩ := exact_palette a ha hr
  let u := fun i j => cay (eps * x i j / 2)
  let p := site (fun r => cvt (ci r)) a u
  have he (t : Ix) : ‖p t - cvt (siteI t)‖ ≤ 1 / (10 : ℝ)^200 := by
    apply le_trans (b := (1 : ℝ) / 10 ^ 212) _ (by norm_num)
    apply torus_round_error ui ai ci factorI prefI a u (fun _ _ _ => rfl) (fun _ _ => rfl) _
      (fun r => by simpa only [cvt_ai] using ha r) (u_approx _ hx) hu
      ai_bound ci_bound factorI_bound (fun r i j => (prefI_bound r i j).trans (by norm_num)) t
    intro r i j
    fin_cases j <;> rfl
  exact witness_from_data p (exposed_of_site_error _ he)
    (four _ _ _ hu (fun r i => hm i r))

end Torus97
