import Submission.Proof.PacketCurveCompanions
import Submission.Proof.PacketPlaneStrata

/-! # A common three-curve position in the pair-full curve-decoration case
Seven is fixed independently of the carrier degree. At most two positions
on each side are plane, including on a line and with repeated entries. -/
namespace Audit104.PacketCurve
noncomputable section
open PacketPlane IntermediateField Finset
open scoped ComplexConjugate Classical
variable {k : Subfield ℂ} [IsAlgClosed k] {P Q Z : IntermediateField k ℂ}
variable (D : PacketPlane.Array P Q Z) (stab : ∀ z∈k, conj z∈k) (nc : D.c.Nonconstant) (curve : ¬D.c.Plane)

include stab nc curve

/-- The count is of positions, not just distinct physical points. -/
theorem side_bound : (univ.filter (fun i ↦ (D.a i).Plane)).card ≤ 2 := by
  by_contra! more
  obtain ⟨i,j,t,ih,jh,th,ij,it,jt⟩ := two_lt_card_iff.mp more
  have I := (mem_filter.mp ih).2; have J := (mem_filter.mp jh).2; have T := (mem_filter.mp th).2
  obtain ⟨A,hA⟩ := (positions D stab nc curve I J).resolve_left (fun e ↦ ij (no_plane_repeat D stab nc curve J I e.symm))
  obtain ⟨B,hB⟩ := (positions D stab nc curve I T).resolve_left (fun e ↦ it (no_plane_repeat D stab nc curve T I e.symm))
  rw [← A.unique nc B] at hB
  exact jt (no_plane_repeat D stab nc curve T J (hA.trans hB.symm))

theorem nonlinear_side_bound (noLine : IsEmpty (Axis k D.c.pt)) : (univ.filter (fun i ↦ (D.a i).Plane)).card ≤ 1 := by
  by_contra! more
  obtain ⟨i,ih,j,jh,ij⟩ := one_lt_card.mp more
  have I := (mem_filter.mp ih).2; have J := (mem_filter.mp jh).2
  rcases positions D stab nc curve I J with e|⟨A,_⟩
  · exact ij (no_plane_repeat D stab nc curve J I e.symm)
  · exact noLine.false A

/-- At every pair-full node with nonconstant curve decoration a single
position has both endpoint ranks at most one. No input about orientation,
root signs, or even distinctness within an endpoint tuple is needed. -/
theorem common_position : ∃ j, ¬(D.a j).Plane ∧ ¬(D.b j).Plane := by
  by_contra none
  let X := univ.filter fun j ↦ (D.a j).Plane; let Y := univ.filter fun j ↦ (D.b j).Plane
  have le : univ ⊆ X ∪ Y := by
    intro i _; by_cases h : (D.a i).Plane
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,not_not.mp (fun n ↦ none ⟨i,h,n⟩)⟩)
  have sum := (card_le_card le).trans (card_union_le X Y)
  have sx : X.card≤2 := side_bound D stab nc curve; have sy : Y.card≤2 := side_bound D.swap stab nc curve
  simp only [card_univ,Fintype.card_fin] at sum; omega

end
end Audit104.PacketCurve

namespace Audit104.PacketCurve
noncomputable section
open PacketPlane ThreeCarriers
variable {K : Type} [Field K] [Algebra K ℝ] [Algebra K ℂ] [IsScalarTower K ℝ ℂ]
  {x y : Fin 7 → ℂ} {c : ℂ} {h : Fin 7 → ℂ}

/-- Cartesian pair-independent inputs with arbitrary repeated tuple entries.
Only injectivity of the actual sites is in `PacketPlane.Proper`. -/
theorem cartesian_position (B : CartesianBases K x y c) (ok : Proper x y c h)
    (curve : ¬CartesianPlane K c) (moving : ¬CartesianConstant K c) :
    ∃ j, ¬CartesianPlane K (x j) ∧ ¬CartesianPlane K (y j) := by
  let D := B.array ok
  have : IsAlgClosed (complexConstants K) := (algebraicClosure.isAlgClosure K ℂ).isAlgClosed
  obtain ⟨j,hx,hy⟩ := common_position D (fun _ h ↦ const_conj h) (fun m ↦ moving (cartesian_constant m)) (fun p ↦ curve ((cartesian_plane_iff D.c).mpr p))
  exact ⟨j,fun p ↦ hx (cartesian_plane (D.a j) p),fun p ↦ hy (cartesian_plane (D.b j) p)⟩

end
end Audit104.PacketCurve
