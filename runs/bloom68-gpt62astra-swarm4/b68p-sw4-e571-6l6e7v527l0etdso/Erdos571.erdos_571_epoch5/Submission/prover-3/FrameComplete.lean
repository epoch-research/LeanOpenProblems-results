import Submission.Frame

/-! # Complete bipartite hosts for powers of good frames -/

namespace Erdos571.Frame
open SimpleGraph

/-- A power of a good frame fits in the complete bipartite graph with as many vertices
on each side as the power has sites. -/
theorem Good.completeCopy {R U E : Type} [Fintype R] [Fintype U] {P : Frame R U E}
    (hP : P.Good) (I : Type) [Fintype I] :
    P.power I ⊑ relGraph (fun (_ _ : Fin (Fintype.card (Sites R U I))) ↦ True) := by
  let label := Fintype.equivFin (Sites R U I)
  let f (v : Sites R U I) : Fin _ ⊕ Fin _ :=
    if P.side (forget v) then .inr (label v) else .inl (label v)
  have dropSide (v : Sites R U I) : Sum.elim id id (f v) = label v := by
    dsimp only [f]
    split <;> rfl
  refine ⟨P.copyPower ⟨f, ?_⟩ (fun i e ↦ ?_)⟩
  · intro x y h
    apply label.injective
    simpa only [dropSide] using congrArg (Sum.elim id id) h
  · change (relGraph _).Adj (f _) (f _)
    simp only [f, forget_lift]
    have h := hP.proper e
    revert h
    cases P.side (P.src e) <;> cases P.side (P.dst e) <;> simp [relGraph]

end Erdos571.Frame
