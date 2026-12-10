import Submission.PathDens
import Submission.CleanPatch

/-!
# Tagged paths as a stretch

The slots on a `PDEdge` are stored in false-to-true order. For an input edge
in true-to-false order we use the same slots, indexed by `Fin.rev`.
-/

namespace Erdos571

open Function SimpleGraph

variable {V : Type} {F : SimpleGraph V} {χ : V → Bool} {k : ℕ}

private theorem slotFirst (e : PDEdge F χ) :
    pdSlot F χ (k + 1) e 0 = pdOld F χ (k + 1) e.val.1 := by simp [pdSlot]

private theorem slotLast (e : PDEdge F χ) :
    pdSlot F χ (k + 1) e (Fin.last (k + 1)) = pdOld F χ (k + 1) e.val.2 := by simp [pdSlot]

private theorem slotInterior (e : PDEdge F χ) (i : Fin k) :
    pdSlot F χ (k + 1) e i.succ.castSucc = .inr (.inr (e, i)) := by
  simp [pdSlot, Nat.ne_of_lt i.isLt]

/-- A slot's position is determined by either its old vertex's color or its interior label. -/
private theorem slotInj (e : PDEdge F χ) : Injective (pdSlot F χ (k + 1) e) := by
  let pos : PDVertex F χ (k + 1) → Fin (k + 2)
    | .inl v => if χ v then Fin.last (k + 1) else 0
    | .inr (.inl _) => 0
    | .inr (.inr (_, i)) => i.succ.castSucc
  apply LeftInverse.injective (f := pdSlot F χ (k + 1) e) (g := pos)
  refine Fin.lastCases ?_ (Fin.cases ?_ fun i => ?_)
  · simp [slotLast, pdOld, pos, e.property.2.2]
  · change pos (pdSlot F χ (k + 1) e 0) = 0
    simp [slotFirst, pdOld, pos, e.property.2.1]
  · rw [slotInterior]

/-- The tagged path graph realizes the stretch of every properly two-colored graph,
including the unsubdivided case `k = 0`. No finiteness or connectedness is required. -/
def pdStretch (F : SimpleGraph V) (χ : V → Bool) (k : ℕ)
    (proper : ∀ {v w}, F.Adj v w → χ v ≠ χ w) : Stretch F (pathDens F χ (k + 1)) k := by
  let edge {v w} (h : F.Adj v w) : PDEdge F χ := ⟨if χ v then (w, v) else (v, w), by
    have hne := proper h
    cases hv : χ v <;> cases hw : χ w <;> simp_all [h.symm]⟩
  have source {v w} (h : F.Adj v w) : s((edge h).val.1, (edge h).val.2) = s(v, w) := by
    cases hv : χ v <;> simp [edge, hv]
  let dir {n : ℕ} (v : V) : Equiv.Perm (Fin n) := if χ v then Fin.revPerm else Equiv.refl _
  let path {v w} (h : F.Adj v w) : Fin (k + 2) ↪ PDVertex F χ (k + 1) :=
    (dir v).toEmbedding.trans ⟨pdSlot F χ (k + 1) (edge h), slotInj (edge h)⟩
  have mid {v w} (h : F.Adj v w) (i : Fin k) :
      path h i.succ.castSucc = .inr (.inr (edge h, dir v i)) := by
    change pdSlot F χ (k + 1) (edge h) (dir v i.succ.castSucc) = _
    cases hv : χ v <;>
      simp [dir, hv, Fin.rev_castSucc, Fin.rev_succ, Fin.succ_castSucc,
        -Fin.castSucc_succ, slotInterior]
  refine {
    old := ⟨pdOld F χ (k + 1), Sum.inl_injective⟩
    tag := pdAnchor F χ (k + 1)
    χ := χ
    tag_adj := by intro v; symm; apply pd_adj_anchor
    tag_ne_old := fun _ _ => Sum.inr_ne_inl
    path := path
    path_zero := ?_
    path_last := ?_
    path_adj := ?_
    mid_ne_old := ?_
    mid_ne_tag := ?_
    mid_edge := ?_ }
  · intro v w h
    change pdSlot F χ (k + 1) (edge h) (dir v 0) = pdOld F χ (k + 1) v
    cases hv : χ v <;> simp [dir, edge, hv, slotFirst, slotLast]
  · intro v w h
    change pdSlot F χ (k + 1) (edge h) (dir v (Fin.last (k + 1))) = pdOld F χ (k + 1) w
    cases hv : χ v <;> simp [dir, edge, hv, slotFirst, slotLast]
  · intro v w h i
    change (pathDens F χ (k + 1)).Adj (pdSlot F χ (k + 1) (edge h) (dir v i.castSucc))
      (pdSlot F χ (k + 1) (edge h) (dir v i.succ))
    cases hv : χ v <;> simp [dir, hv, Fin.rev_castSucc, Fin.rev_succ]
    · apply pd_adj_slot
    · symm; apply pd_adj_slot
  · intro v w h i u; rw [mid h i]; exact Sum.inr_ne_inl
  · intro v w h i t; rw [mid h i]; simp [pdAnchor]
  · intro v w v' w' h h' i j heq
    rw [mid h i, mid h' j] at heq
    have ee : edge h = edge h' := congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj heq))
    calc
      s(v, w) = s((edge h).val.1, (edge h).val.2) := (source h).symm
      _ = s((edge h').val.1, (edge h').val.2) :=
        congrArg (fun e : PDEdge F χ => s(e.val.1, e.val.2)) ee
      _ = s(v', w') := source h'

end Erdos571
