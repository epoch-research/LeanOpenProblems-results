import Submission.HN.R5Lift

/-! The all-double obstruction on the unnormalized principal turn, with the periodic
palette evaluated at the physical, unwrapped angle. -/

namespace HNAllDouble
open MeasureTheory R5Angles
open scoped Real

/-- A periodic palette cannot have two hues almost everywhere, avoid the physical
ordered two-sums, and be disjoint from its next `π/3` translate. -/
theorem no_all_double_of_periodic (x : ℂ) (c : ℂ → Fin 5) (hc : R5Lift.Proper5 c)
    (P : ℝ → Finset (Fin 5)) (hP : AEMeasurable P m) (hper : Function.Periodic P (2 * π))
    (h2 : ∀ᵐ θ ∂m, 2 ≤ (P θ).card)
    (hsum : ∀ᵐ p ∂m.prod m,
      c (x + (Circle.exp p.1 : ℂ) + (Circle.exp p.2 : ℂ)) ∉ P p.1)
    (hdisj : ∀ᵐ θ ∂m, Disjoint (P θ) (P (θ + π / 3))) : False := by
  have hstep : ∀ᵐ θ ∂m, Disjoint (P θ) (P (argCircle (Circle.exp (θ + π / 3)))) := by
    simpa only [periodic_apply_argCircle_exp hper] using hdisj
  exact R5Lift.no_all_double_angles x c hc P hP h2 hsum hstep

end HNAllDouble
