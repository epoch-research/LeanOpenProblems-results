import Submission.HeavyDefs
import Submission.PortModel

/-! # An anchored grid as a port model for the complete relation -/

namespace Erdos571.Heavy

open Function Finset

/-- Use the grid's base embedding for the anchors and branch vertices, and the
strictly internal vertices of each route for the corresponding edge's ports. -/
def AnchoredGrid.toPort {V : Type*} {G : SimpleGraph V} {s l : ℕ}
    (a : AnchoredGrid G (l + 1) s) : PortModel G (fun (_ _ : Fin s) => True) l := by
  let E := PortEdge (fun (_ _ : Fin s) => True)
  let inner (q : E × Fin l) := (a.route q.1.val).p q.2.castSucc.succ
  have memInner (e : E) (i : Fin l) : inner (e, i) ∈ (a.route e.val).inside := by
    classical
    unfold Route.inside
    exact mem_image.mpr ⟨i.castSucc.succ, mem_filter.mpr ⟨mem_univ _,
      i.castSucc.succ_ne_zero, i.castSucc.succ_ne_last_iff.mpr i.castSucc_ne_last⟩, rfl⟩
  have innerInj : Injective inner := by
    rintro ⟨e, i⟩ ⟨f, j⟩ he
    by_cases hef : e = f
    · subst f
      have hij := (a.route e.val).inj he
      exact congrArg (Prod.mk e) (Fin.castSucc_injective _ (Fin.succ_injective _ hij))
    · have hd := a.separate (fun hval : e.val = f.val => hef (Subtype.ext hval))
      exact (disjoint_left.mp hd (he ▸ memInner e i) (memInner f j)).elim
  -- Reassociate the sites so the whole base can be embedded as one summand.
  let split := (Equiv.sumAssoc Bool (Fin s ⊕ Fin s) (E × Fin l)).symm
  let pt := Sum.elim a.base inner ∘ split
  have hinj : Injective pt := by
    apply Injective.comp _ split.injective
    apply a.base.injective.sumElim innerInj
    rintro u ⟨e, i⟩ he
    exact a.avoid e.val u (he.symm ▸ memInner e i)
  have along (e : E) (t : Fin (l + 2)) : pt (portRoute l e t) = (a.route e.val).p t := by
    refine Fin.cases ?_ (fun i => ?_) t
    · rw [portRoute, stretched_zero]
      exact (a.route e.val).fst.symm
    · refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [Fin.succ_last, portRoute, stretched_last]
        exact (a.route e.val).lst.symm
      · rw [portRoute, stretched_inner]
        rfl
  refine { pt := ⟨pt, hinj⟩, left := a.aleft, right := a.aright, edge := fun e i => ?_ }
  change G.Adj (pt (portRoute l e i.castSucc)) (pt (portRoute l e i.succ))
  rw [along, along]
  exact (a.route e.val).steps i

end Erdos571.Heavy
