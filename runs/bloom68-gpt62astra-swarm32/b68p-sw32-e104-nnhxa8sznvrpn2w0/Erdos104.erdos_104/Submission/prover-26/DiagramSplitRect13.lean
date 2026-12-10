import Submission.HighCurve13
import Submission.DiagramWindows27

/-! # No persistent based diagram over a finitely generated hyperreal coordinate field

Use one common motion of the entire coordinate field and the two split partner
windows of the original diagram. The height comparison is valid also at zero.
-/

namespace Erdos104
open Filter Wronskian

universe u v

/-- The classifier and the common motion use the same total pole degree. -/
theorem CommonMotion27.Motion.height0_eq_motionHeight {F : Type u} [Field F] [CharZero F]
    (m : CommonMotion27.Motion.{u,v} F) (x : m.K) : height0 m.hF x = m.H x := by
  change TauCeti.Divisor.degree (poles0 m.hF x) = m.H x
  refine (congrArg TauCeti.Divisor.degree ?_).trans (m.degree_poleDiv x)
  ext P
  exact (poles0_apply m.hF x P).trans (DivSpeed.Concrete.poleDiv_apply m.hF P x).symm

/-- A persistent based diagram with a nontrivial window filter cannot exist in
an essentially finite type subfield of the hyperreals. -/
theorem CofullPins.Diagram.false_of_splitRect {F : Subfield Hyperreal}
    [Algebra.EssFiniteType ℚ F] {E R : Type*} {l : Filter R} [l.NeBot]
    (d : CofullPins.Diagram F E R l) : False := by
  obtain ⟨m⟩ := d.exists_motion
  let U := Ultrafilter.of l
  have hU : (U : Filter R) ≤ l := Ultrafilter.of_le l
  let W := d.splitWindows m
  let N := fun r ↦ (W.B r).card
  obtain ⟨az, aw⟩ := d.splitWindows_pin_inj m
  refine HighCurve13.unbounded_height_rectangle_false m.hF m.delta W U N
    ((d.splitWindows_grow m).mono_left hU) 1 d.Krow d.Krow_pos az aw
    (d.splitWindows_valid m U) ?_ ?_ (fun i ↦ (d.splitWindows_rich m i).filter_mono hU)
  · exact .of_forall fun r ↦ by simp [N, W, d.splitWindows_C_eq_B m]
  · refine .of_forall fun r p hp ↦ ?_
    have hB : p ∈ (d.splitWindows m).B r := hp.elim id id
    obtain ⟨x, rfl⟩ := d.splitWindows_range m hB
    change height0 m.hF (m.z x) = height0 m.hF (m.w x)
    simpa only [m.height0_eq_motionHeight] using m.H_z_eq_w x

end Erdos104
