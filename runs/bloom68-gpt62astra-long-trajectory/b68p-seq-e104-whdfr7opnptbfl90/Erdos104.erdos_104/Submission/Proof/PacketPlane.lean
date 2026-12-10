import Submission.Proof.PacketPlaneStrata
import Submission.Proof.PacketPlaneRaw
import Submission.Proof.PacketPlanePlaces
import Submission.Proof.PacketPlaneOrientation
import Submission.Proof.PacketPlanePositionRank
import Submission.Proof.PacketStrata

/-! # Plane packet classification and the remaining SevenCorner interface
All plane branches and all fixed features are disposed of before the
separate curve fingerprint is called. The rank and all-sheet lemmas are
also exported for clients working directly with marginal fields. -/
namespace PacketStrata.Physical
noncomputable section
open Audit104.PacketPlane

/-- Only a nonconstant, non-plane decoration remains, with exactly one plane
end per position and no fixed measured feature. -/
def MixedResidual (K : IntermediateField ℚ ℝ) (w : Row 7) : Prop :=
  (∀ j f, ¬CartesianConstant K (feature f w j)) ∧ ¬CartesianPlane K (pin w 2 0) ∧
    ∀ j, (CartesianPlane K (pin w 0 j) ∧ ¬CartesianPlane K (pin w 1 j)) ∨
      (¬CartesianPlane K (pin w 0 j) ∧ CartesianPlane K (pin w 1 j))

/-- Plug in just the separate mixed curve-decoration fingerprint. The
three-curve exit, if present, must refer to a single common position. -/
theorem seven_corner_of_mixed (mixed : Generic 7 MixedResidual) : SevenCorner := by
  intro b _ p x y c h w ok ind
  by_cases fixed : ∃ j f, CartesianConstant (Base p) (feature f w j)
  · exact .inr fixed
  by_cases plane : PlaneBranch (Base p) w
  · exact .inr (plane_feature ok ind plane)
  have nc : ¬CartesianPlane (Base p) (pin w 2 0) := fun hc ↦ plane (.inl hc)
  by_cases cold : ∃ j, ¬CartesianPlane (Base p) (pin w 0 j) ∧ ¬CartesianPlane (Base p) (pin w 1 j)
  · obtain ⟨j,a,b⟩ := cold
    exact .inl ⟨j,fun r ↦ by fin_cases r; exact a; exact b; exact nc⟩
  apply mixed p w ok _ ind
  refine ⟨fun j f hc ↦ fixed ⟨j,f,hc⟩,nc,fun j ↦ ?_⟩
  by_cases ap : CartesianPlane (Base p) (pin w 0 j)
  · exact .inl ⟨ap,fun bp ↦ plane (.inr ⟨j,ap,bp⟩)⟩
  · exact .inr ⟨ap,not_not.mp fun bp ↦ cold ⟨j,ap,bp⟩⟩

end
end PacketStrata.Physical
