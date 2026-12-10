import Submission.Proof.PacketCurveCount
import Submission.Proof.PacketPlane

/-! # The curve-decoration residual and its finite packet endpoint
The new input to finite descent is an actual theorem of the `Generic` type.
The numerical lists, including all exceptional specializations, are quantified
*after* the price in the existing counting theorem. -/
namespace Audit104.PacketCurve
noncomputable section
open PacketPlane PacketStrata PacketStrata.Physical
open scoped Classical

/-- Exactly the rank hypothesis provided by a wall on the decoration; it
also allows a constant decoration at a descendant of that chart. -/
abbrev CurveBranch (K : IntermediateField ℚ ℝ) (w : Row 7) := ¬CartesianPlane K (pin w 2 0)

private theorem proper_sites {w : Row 7} (ok : Physical.Proper w) : PacketPlane.Proper (pin w 0) (pin w 1) (pin w 2 0) (hub w) :=
  ⟨ok.2.2.1,fun j ↦ (ok.2.1 j).ne (by decide : (0:Role)≠1),fun j ↦ (ok.2.1 j).ne (by decide : (0:Role)≠2),
    fun j ↦ (ok.2.1 j).ne (by decide : (1:Role)≠2),fun j ↦ by simpa only [dist_eq_norm] using ok.1 0 j,
    fun j ↦ by simpa only [dist_eq_norm] using ok.1 1 j,fun j ↦ by rw [← dist_eq_norm]; exact ok.1 2 j⟩

/-- The curve-decoration branch of the generic finite counting contract. -/
theorem curve_generic : Generic 7 CurveBranch := by
  intro b _ p w ok hc ind
  by_cases fixed : CartesianConstant (Base p) (pin w 2 0)
  · exact .inr ⟨0,.inl 2,fixed⟩
  obtain ⟨B⟩ := plane_bases ind
  obtain ⟨j,x,y⟩ := cartesian_position B (proper_sites ok) hc fixed
  exact .inl ⟨j,fun r ↦ by fin_cases r; exact x; exact y; exact hc⟩

/-- Direct plug-in for `seven_corner_of_mixed`. In fact the hypothesized
mixed packet without any constant feature is impossible. -/
theorem mixed_impossible {b : Type} {p : b → ℝ} {w : Row 7} (ok : Physical.Proper w)
    (mixed : MixedResidual (Base p) w) (ind : IndependentStates (full 7) p w) : False := by
  obtain ⟨B⟩ := plane_bases ind
  obtain ⟨j,x,y⟩ := cartesian_position B (proper_sites ok) mixed.2.1 (mixed.1 0 (.inl 2))
  exact (mixed.2.2 j).elim (fun h ↦ x h.1) (fun h ↦ y h.2)

theorem mixed_generic : Generic 7 MixedResidual := fun _ _ ok h ind ↦ (mixed_impossible ok h ind).elim

/-- All three pair projections, no prescribed carriers. Other branches are
exactly the previously checked `PacketPlane` classification. -/
theorem seven_corner : SevenCorner := seven_corner_of_mixed mixed_generic

/-- A uniform bound on actual finite pools in the existing natural-number
`PacketCap` interface, with neither a classification nor a degree premise. -/
theorem packet_power : ∃ A : ℕ, ∀ M : VelocityReflect.Table, ∃ N : ℕ, PacketBlock.Seven.PacketCap M N ∧
    N^(denominator 30) ≤ A*M.pins.card^(2*denominator 30-1) := seven_power seven_corner

end
end Audit104.PacketCurve
