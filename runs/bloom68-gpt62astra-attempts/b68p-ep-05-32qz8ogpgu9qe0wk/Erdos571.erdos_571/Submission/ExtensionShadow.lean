import Submission.Common

/-! The oriented shadow of a system of capped paths. -/
namespace Ex571.Extension
open Finset SimpleGraph
noncomputable section

namespace Shadow
variable {V : Type} {G : SimpleGraph V} {k : ℕ} (H : Caps G k)

abbrev S := ↥H.L ⊕ ↥H.R

def adj : S H → S H → Prop
  | .inl x, .inr y => (x.val, y.val) ∈ H.E
  | .inr y, .inl x => (x.val, y.val) ∈ H.E
  | _, _ => False

def graph : SimpleGraph (S H) where
  Adj := adj H
  symm := ⟨by rintro (x|y) (x'|y') h <;> exact h⟩
  loopless := ⟨by rintro (x|y) <;> exact id⟩

theorem proper : Proper (graph H) Sum.isRight := by
  rintro (x|y) (x'|y') h <;> first | exact h.elim | simp

private def symEdge (e : H.E) : Sym2 (S H) :=
  s(Sum.inl ⟨e.val.1, (H.ends _ e.property).1⟩, Sum.inr ⟨e.val.2, (H.ends _ e.property).2⟩)

private def edgeEmb : ↥H.E ↪ Sym2 (S H) where
  toFun := symEdge H
  inj' := by
    intro e f he
    unfold symEdge at he; simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      false_and, or_false, Subtype.mk.injEq] at he
    exact Subtype.ext (Prod.ext he.1 he.2)

open Classical in
private theorem edges : (graph H).edgeFinset = univ.map (edgeEmb H) := by
  ext q; constructor
  · induction q using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, mem_map]
      intro h
      rcases u with x|y <;> rcases v with x'|y'
      · exact h.elim
      · exact ⟨⟨(x.val,y'.val),h⟩, mem_univ _, rfl⟩
      · exact ⟨⟨(x'.val,y.val),h⟩, mem_univ _, Sym2.eq_swap⟩
      · exact h.elim
  · intro h
    obtain ⟨e,_,rfl⟩ := mem_map.mp h
    exact mem_edgeFinset.mpr (show adj H (.inl _) (.inr _) from e.property)

open Classical in
@[simp] theorem card_edges : (graph H).edgeFinset.card = H.E.card := by rw [edges]; simp
@[simp] theorem card_vertices : Fintype.card (S H) = H.L.card + H.R.card := by simp [S]

def val : S H → V := Sum.elim Subtype.val Subtype.val

open Classical in
theorem val_mem (x : S H) : val H x ∈ H.L ∪ H.R := by
  cases x with
  | inl x => exact mem_union_left _ x.property
  | inr y => exact mem_union_right _ y.property

theorem val_inj : Function.Injective (val H) := by
  rintro (x|y) (x'|y') h
  · exact congrArg Sum.inl (Subtype.ext h)
  · change x.val = y'.val at h
    exact (Finset.disjoint_left.mp H.disj x.property (h.symm ▸ y'.property)).elim
  · change y.val = x'.val at h
    exact (Finset.disjoint_left.mp H.disj x'.property (h ▸ y.property)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

def pole : Bool → V | false => H.s | true => H.t

theorem pole_adj (x : S H) : G.Adj (pole H x.isRight) (val H x) := by
  cases x with
  | inl x => exact H.leftAdj _ x.property
  | inr y => exact H.rightAdj _ y.property

open Classical in
theorem pole_out (b : Bool) : pole H b ∉ H.L ∪ H.R := by cases b <;> first | exact H.outside.1 | exact H.outside.2

theorem pole_inj : Function.Injective (pole H) := by
  rintro (a|a) (b|b) h <;> first | rfl | exact (H.st h).elim | exact (H.st h.symm).elim

end Shadow
end
end Ex571.Extension
