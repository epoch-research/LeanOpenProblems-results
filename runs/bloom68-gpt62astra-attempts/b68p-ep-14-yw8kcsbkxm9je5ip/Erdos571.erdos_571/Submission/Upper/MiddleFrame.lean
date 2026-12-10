import Submission.Upper.MiddleDrawing
import Submission.Upper.Frame

/-! # The unsplit hub-and-terminal tree drawn in star states

Use every slot of a hub list (one per sheet), but only one slot of a
terminal list (shared by *all* sheets). Only hubs use their star center. -/

namespace Erdos571.Local.Middle
open Finset SimpleGraph Batch Hub

variable {V : Type} {G : SimpleGraph V} {h k Q t b u D : ℕ} {a : Hubs h → ℕ}

/-- The unsplit nodes are indexed by the same disjoint sum as `Hub.Root`:
a hub or a labeled terminal at a hub. -/
def coreParent : Root a → Option (Root a)
  | .inl i => Fin.cases none (fun j ↦ some (.inl j.castSucc)) i
  | .inr l => some (.inl l.1)

def coreRank : Root a → ℕ
  | .inl i => i.val
  | .inr l => l.1.val+1

lemma core_earlier (x p : Root a) (he : coreParent x = some p) : coreRank p < coreRank x := by
  rcases x with i | l
  · induction i using Fin.cases with
    | zero => simp [coreParent] at he
    | succ j => simp [coreParent] at he; subst p; exact j.castSucc_lt_succ
  · cases he; exact Nat.lt_succ_self _

private def slotPosition (first : Fin t) : Slots a t ↪ Root a × Option (Fin t) where
  toFun
    | .inl (.inl i) => (.inl i,none)
    | .inl (.inr l) => (.inr l,some first)
    | .inr (z,i) => (.inl i,some z)
  inj' := by
    rintro ((i|l)|⟨z,i⟩) ((j|m)|⟨w,j⟩) e <;> simp_all

/-- Convert an arbitrary such star drawing to a liftable skeleton, without
requiring any host edges between centers. -/
def StarDrawing.frame (F : StarDrawing G t (RichEnds G k Q) (coreParent (a := a))) (ht : 0 < t) :
    Frame a k t G Q := by
  let first : Fin t := ⟨0,ht⟩
  let names : Root a × Option (Fin t) ↪ V := ⟨_,F.distinct⟩
  refine ⟨(slotPosition first).trans names,?_,?_⟩
  · intro z i; exact (F.ordinary (.inl i) z).symm
  · rintro z (i | l)
    · exact F.cross (.inl i.succ) (.inl i.castSucc) (by simp [coreParent]) z z
    · exact F.cross (.inr l) (.inl l.1) rfl z first

/-- In a pruned family with enough room, the required frame exists. -/
theorem Core.frame [Fintype V] [DecidableRel G.Adj] (C : Core G b t (RichEnds G k Q) u)
    (ht : 0 < t) (deg : ∀ v, G.degree v ≤ D)
    (room : hitBudget (Fintype.card (Root a)) b t * D^(b+t) < u) : Nonempty (Frame a k t G Q) := by
  obtain ⟨drawing⟩ := C.draw_stars deg coreParent coreRank core_earlier room
  exact ⟨drawing.frame ht⟩

end Erdos571.Local.Middle
