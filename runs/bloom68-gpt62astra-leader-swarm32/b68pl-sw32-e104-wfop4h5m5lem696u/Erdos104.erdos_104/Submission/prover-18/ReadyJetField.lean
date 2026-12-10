import Submission.CurveDiagram
import Submission.JetFieldBudget
/-! # Jet fields on a prepared gauge diagram -/

namespace Erdos104.CurveDiagram
open TauCeti

/-- The sparse bank in `Ready` supplies a jet field on any finite set of tests,
including the empty set. The tower is the given rational-parameter tower. -/
theorem Ready.jetField {F I E : Type*} [Field F] [Algebra ℂ F] [Algebra (RatFunc ℂ) F]
    [IsScalarTower ℂ (RatFunc ℂ) F] [Fintype I] [Fintype E]
    {hF : IsFunctionField ℂ F} {D : GaugeLayer.Diagram F I E} {d R H L : ℕ}
    (r : Ready hF D d R H L) (tests : Finset (Place ℂ F)) :
    Nonempty (JetInterpolation.TC.JetField hF tests (2 + 2 * L) H) := by
  have : FiniteDimensional (RatFunc ℂ) F := Module.Finite.of_basis r.basis
  exact PlaceBudget.ratFunc_jetField hF tests r.basis r.div r.ord_basis L H r.degree r.genus_le

end Erdos104.CurveDiagram
