import Submission.HN.P2Analytic.Koopman
import Submission.HN.HN12.Radial

/-! # Measurable transfer for the unit-distance graph of the plane
Given an arbitrary proper finite coloring, construct a possibly *different*
Lebesgue measurable coloring with the same number of colors. -/

noncomputable section
namespace P2Analytic
open MeasureTheory

/-- Isometric (not necessarily strongly continuous) action on the real
Hilbert space of the rotation-invariant stationary probability law. -/
def motion {k : ℕ} (c : ℂ → Fin k) : HNTemp.Motion (H c) where
  U := U c
  U_zero := U_zero c
  U_add := U_add c
  R := R c
  R_one := R_one c
  R_mul := R_mul c
  intertwine := R_U c

/-- Any plane unit-distance coloring into `Fin k` yields a Lebesgue-measurable
unit-distance coloring into `Fin k`, proper at all vertices. -/
theorem proper_measurable_of_proper {k : ℕ} (c : ℂ → Fin k)
    (hc : ∀ x y : ℂ, ‖x-y‖ = 1 → c x ≠ c y) :
    ∃ d : ℂ → Fin k, AEMeasurable d volume ∧ ∀ x y, ‖x-y‖ = 1 → d x ≠ d y := by
  let : NeZero k := ⟨fun h ↦ by cases h; exact Fin.elim0 (c 0)⟩
  let M := motion c
  apply measurable_coloring_of_continuous_kernel c hc M.globalSpace
  · intro f
    rfl
  · intro i u
    exact M.kernel_globalProj_eq_of_ne_zero (f := colorVector c i) (R_colorVector c · i) (Circle.coe_ne_zero u)

end P2Analytic
