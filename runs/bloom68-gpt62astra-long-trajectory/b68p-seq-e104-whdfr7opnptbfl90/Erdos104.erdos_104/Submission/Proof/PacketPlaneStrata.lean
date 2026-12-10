import Submission.Proof.PacketPlaneCartesian
import Submission.Proof.PacketStrataPower

/-! # PacketStrata adapter: the two plane branches of the seven-corner contract
The premise refers to ordinary Cartesian coordinates over `Base p`. No extra
field-theoretic independence hypothesis is left for the numerical client. -/
namespace PacketStrata.Physical
noncomputable section
open IntermediateField Set Audit104.PacketPlane Audit104.RectangleIncidence
open scoped Classical
variable {b : Type} {p : b → ℝ} {w : Row 7}

private theorem clocks_cover {γ : Type} {v : γ → ℝ} {z : ℝ} (h : z∈Hull (Sum.elim p v)) : z∈acl (Base p) (range v) := by
  have e := mem_acl.mp h
  rw [Sum.elim_range,← adjoin_adjoin_left] at e; exact mem_acl.mpr e

/-- Build the three bases from the numerical pair-rank and whole-state span
tests. No tuple is duplicated, and no hub is put into a marginal. -/
theorem plane_bases (hs : IndependentStates (full 7) p w) :
    Nonempty (CartesianBases (Base p) (pin w 0) (pin w 1) (pin w 2 0)) := by
  obtain ⟨L,_,span,free⟩ := hs
  refine ⟨⟨fun a ↦ L a,state L w,?_,free⟩⟩
  intro a i q; have H := clocks_cover (span a _ (in_full a i q))
  fin_cases a <;> fin_cases q <;> exact H

private theorem actual_marks (ok : Proper w) : Audit104.PacketPlane.Proper (pin w 0) (pin w 1) (pin w 2 0) (hub w) :=
  ⟨ok.2.2.1,fun j ↦ (ok.2.1 j).ne (by decide : (0:Role)≠1),fun j ↦ (ok.2.1 j).ne (by decide : (0:Role)≠2),
    fun j ↦ (ok.2.1 j).ne (by decide : (1:Role)≠2),fun j ↦ by simpa only [dist_eq_norm] using ok.1 0 j,fun j ↦ by simpa only [dist_eq_norm] using ok.1 1 j,fun j ↦ by rw [show pin w 2 0 = pin w 2 j from rfl,← dist_eq_norm]; exact ok.1 2 j⟩

/-- A single plane–plane match gives the actual translate feature even if
other tuple coordinates are constant. -/
theorem plane_plane_feature (ok : Proper w) (hs : IndependentStates (full 7) p w) {i : Fin 7}
    (a : CartesianPlane (Base p) (pin w 0 i)) (b : CartesianPlane (Base p) (pin w 1 i)) :
    ∃ j, CartesianConstant (Base p) (feature (.inr true) w j) := by
  obtain ⟨B⟩ := plane_bases hs
  obtain ⟨j,v,cv,hv⟩ := B.plane_plane (actual_marks ok) a b
  refine ⟨j,?_⟩; change CartesianConstant (Base p) (hub w j-pin w 2 0); rwa [hv,add_sub_cancel_left]

def PlaneBranch (K : IntermediateField ℚ ℝ) (w : Row 7) : Prop :=
  CartesianPlane K (pin w 2 0) ∨ ∃ i, CartesianPlane K (pin w 0 i) ∧ CartesianPlane K (pin w 1 i)

/-- The stronger, constant-feature side of `Classified`; never a claim that
all seven ends are on carriers of bounded degree. -/
theorem plane_feature (ok : Proper w) (hs : IndependentStates (full 7) p w) (branch : PlaneBranch (Base p) w) :
    ∃ j f, CartesianConstant (Base p) (feature f w j) := by
  obtain ⟨B⟩ := plane_bases hs
  rcases B.classify (actual_marks ok) branch with ⟨j,a|b⟩|⟨j,v,cv,hv⟩
  · exact ⟨j,.inl 0,a⟩
  · exact ⟨j,.inl 1,b⟩
  · refine ⟨j,.inr true,?_⟩; change CartesianConstant (Base p) (hub w j-pin w 2 0); rwa [hv,add_sub_cancel_left]

theorem plane_generic : Generic 7 PlaneBranch := fun _ _ ok hb ind ↦ .inr (plane_feature ok ind hb)

/-- The plane part of `SevenCorner`, on the exact packed data. -/
theorem plane_corner (p : b → ℝ) (x y : Fin 7 → ℂ) (c : ℂ) (h : Fin 7 → ℂ)
    (ok : Proper (pack x y c h)) (hs : IndependentStates (full 7) p (pack x y c h))
    (branch : CartesianPlane (Base p) c ∨ ∃ i, CartesianPlane (Base p) (x i) ∧ CartesianPlane (Base p) (y i)) :
    Classified (Base p) (pack x y c h) := .inr (plane_feature ok hs branch)

end
end PacketStrata.Physical
