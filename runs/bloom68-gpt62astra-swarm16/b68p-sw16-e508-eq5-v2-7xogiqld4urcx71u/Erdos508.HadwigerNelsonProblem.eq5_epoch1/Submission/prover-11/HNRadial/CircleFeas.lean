import Submission.HNRadial.OrdinaryFeas
import Submission.HNRadial.HNMin
import Submission.HNRadial.CircleAC

/-! # The unrestricted-coloring → feasible-measurable stage

These statements use the actual `HNMin.Feas` of the minimization stage and
`CircleAC.σ`, the angular probability on the unit circle. -/

namespace HNRadial
open MeasureTheory SimpleGraph

/-- The witness can be chosen before the direction law, for every finite palette. -/
theorem universal_feas {k : ℕ} (h : (UnitDistancePlaneGraph Set.univ).Colorable k) :
    ∃ p : Fin k → ℂ → ℝ, ∀ (σ : Measure ℂ) [SFinite σ],
      (∀ᵐ u ∂σ, ‖u‖ = 1) → HNMin.Feas σ Set.univ p :=
  universal_feas_of_colorable h

/-- Five ordinary colors on the unit-distance plane graph imply a feasible
measurable five-palette on the whole plane for uniform angular sampling. -/
theorem ordinary_feas_circle (h : (UnitDistancePlaneGraph Set.univ).chromaticNumber ≤ 5) :
    ∃ p : Fin 5 → ℂ → ℝ, HNMin.Feas CircleAC.σ Set.univ p :=
  ordinary_feas h CircleAC.σ (by simpa using CircleAC.ae_norm_circleLaw 1)

end HNRadial
