import Submission.OneSideRoutes713
import Submission.Route713.Spine
import Submission.Route713.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Interpreting the W lens in the OneSide graph

`BookRole.y` is the extra common neighbor, `BookRole.w` the chosen spine
partner. The free flag port is a different vertex (`TieRole.none`), adjacent
to the line endpoint. Only the names of local roles are changed here.
-/

namespace Route713

open Finset SimpleGraph Erdos713.OneSide

private def pageEquiv : Page ≃ Fin 8 :=
  (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin 4))).trans finProdFinEquiv

/-- The physical labels of a lens are exactly the OneSide book roles. -/
def osBookEquiv : BookRole ≃ LensRole where
  toFun
    | .x => some .l | .y => none | .w => some .r
    | .a i => some (.a (pageEquiv i)) | .b i => some (.b (pageEquiv i))
  invFun
    | none => .y | some .l => .x | some .r => .w
    | some (.a i) => .a (pageEquiv.symm i) | some (.b i) => .b (pageEquiv.symm i)
  left_inv := by rintro (_|_|_|i|i) <;> simp
  right_inv := by rintro (_|(_|_|i|i)) <;> simp

private theorem os_book_edges {V : Type*} {G : SimpleGraph V} {h w : V}
    (p : LensPlacement G h w) (a b : BookRole) (hab : bookArc a b) :
    G.Adj (p.emb (osBookEquiv a)) (p.emb (osBookEquiv b)) := by
  cases a <;> cases b <;> first
    | exact False.elim hab
    | apply p.book
      first | exact trivial | exact congrArg pageEquiv hab

/-- A fresh arc is a tie obeying the original OneSide `TieRules`, on exactly
its original 20 roles. This does not require a finite ambient graph. -/
theorem robust_of_arc {V : Type*} (G : SimpleGraph V) {h z : V}
    (arc : Arc G (ActualLens G) 3000 h z) : Robust G h z := by
  intro U hU
  obtain ⟨w, hwU, hzw, E, ⟨p, rfl⟩, hdisj⟩ := arc U hU
  let book : BookRole ↪ V := osBookEquiv.toEmbedding.trans p.emb
  let e : TieRole ↪ V := book.optionElim w (fun ⟨i, hi⟩ => (p.fresh (osBookEquiv i)).2 hi)
  refine ⟨e, ⟨hzw.symm, p.hx, p.hy, p.wx, p.wy, os_book_edges p⟩, ?_⟩
  rintro (_|i)
  · exact hwU
  · exact disjoint_left.mp hdisj (mem_map.mpr ⟨osBookEquiv i, mem_univ _, rfl⟩)

/-- Physically disjoint skeleton labels with W arcs on the specified
incidences give a copy of the actual OneSide graph, including all dummy ports. -/
theorem copy_of_arcs {V : Type*} (G : SimpleGraph V) (C : SVertex ↪ V)
    (hr : ∀ p l, inc p l → Arc G (ActualLens G) 3000 (C (.inl p)) (C (.inr l))) :
    Nonempty (F.Copy G) :=
  of_robust C fun p l hi => robust_of_arc G (hr p l hi)

end Route713
