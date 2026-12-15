import Submission.Apex.BalanceTransform
import Submission.Apex.CriticalFamilies

/-! A labelled copy of the enlarged graph from internally disjoint paths. -/

namespace Apex

open Function SimpleGraph Erdos571Rooted
open scoped Classical

set_option autoImplicit false

variable {V W : Type*} [Fintype V] {F : SimpleGraph V} {χ : ProperColoring F}
  {k : ℕ} {G : SimpleGraph W}

/-- A realization of the short apices and the private subdivision paths. -/
structure EnlargedModel (F : SimpleGraph V) (χ : ProperColoring F) (k : ℕ) (G : SimpleGraph W) where
  old : V ↪ W
  apex : Bool ↪ W
  apex_ne_old : ∀ c v, apex c ≠ old v
  short : ∀ v, G.Adj (old v) (apex (χ.val v))
  row : BalanceOldEdge F χ → Fin (k+2) → W
  row_first : ∀ e, row e 0 = old e.val.1
  row_last : ∀ e, row e (Fin.last (k+1)) = old e.val.2
  row_adj : ∀ e (i : Fin (k+1)), G.Adj (row e i.castSucc) (row e i.succ)
  inside_injective : Injective (fun p : BalanceOldEdge F χ × Fin k ↦ row p.1 p.2.castSucc.succ)
  inside_ne_old : ∀ e (i : Fin k) v, row e i.castSucc.succ ≠ old v
  inside_ne_apex : ∀ e (i : Fin k) c, row e i.castSucc.succ ≠ apex c

namespace EnlargedModel

private def vertex (M : EnlargedModel F χ k G) : BalanceVertex ∅ F χ k → W
  | .inl v => M.old v
  | .inr (.inl (e,i)) => M.row e i.castSucc.succ
  | .inr (.inr c) => M.apex c.val

private theorem vertex_injective (M : EnlargedModel F χ k G) : Injective M.vertex := by
  rintro (v | (p | c)) (w | (q | d)) h
  · exact congrArg Sum.inl (M.old.injective h)
  · exact ((M.inside_ne_old q.1 q.2 v) h.symm).elim
  · exact ((M.apex_ne_old d.val v) h.symm).elim
  · exact ((M.inside_ne_old p.1 p.2 w) h).elim
  · exact congrArg (Sum.inr ∘ Sum.inl) (M.inside_injective h)
  · exact ((M.inside_ne_apex p.1 p.2 d.val) h).elim
  · exact ((M.apex_ne_old c.val w) h).elim
  · exact ((M.inside_ne_apex q.1 q.2 c.val) h.symm).elim
  · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (M.apex.injective h))

private theorem vertex_row (M : EnlargedModel F χ k G) (e : BalanceOldEdge F χ)
    (i : Fin (k+2)) : M.vertex (BalancePosition ∅ F χ k e i) = M.row e i := by
  refine Fin.cases ?_ (Fin.lastCases ?_ ?_) i
  · simpa only [Balance_position_zero, vertex] using (M.row_first e).symm
  · rw [Fin.succ_last, Balance_position_last, M.row_last]
    rfl
  · intro j
    rw [Balance_position_inside]
    rfl

/-- Realizations give actual non-induced copies, including the case `k=0`. -/
def copy (M : EnlargedModel F χ k G) : (BalanceEnlarged F χ k).Copy G where
  toHom := ⟨M.vertex, by
    intro x y h
    obtain ⟨p, h | h⟩ := Balance_adj_iff.mp h
    · rcases h with ⟨rfl,rfl⟩
      rcases p with ⟨e,i⟩ | v
      · simpa only [BalanceEnds, vertex_row] using M.row_adj e i
      · exact M.short v.val
    · rcases h with ⟨rfl,rfl⟩
      apply SimpleGraph.Adj.symm
      rcases p with ⟨e,i⟩ | v
      · simpa only [BalanceEnds, vertex_row] using M.row_adj e i
      · exact M.short v.val⟩
  injective' := M.vertex_injective

end EnlargedModel

end Apex
