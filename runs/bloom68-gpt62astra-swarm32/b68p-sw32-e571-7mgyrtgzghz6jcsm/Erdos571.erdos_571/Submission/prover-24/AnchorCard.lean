import Submission.AnchorBase
import Submission.SegmentCard

/-! # Number of edges in the anchored path transform -/

namespace Erdos571.Anchor

open Function SimpleGraph

variable {R U : Type} (T : SimpleGraph (R ⊕ U)) (c : R ⊕ U → Bool) (m : ℕ)

private theorem finPositions {m : ℕ} (i : Fin (m+2)) :
    i = 0 ∨ i = Fin.last (m+1) ∨ ∃ t : Fin m, i = t.castSucc.succ := by
  refine Fin.cases (Or.inl rfl) (fun j => ?_) i
  refine Fin.lastCases (Or.inr (Or.inl rfl)) ?_ j
  exact fun t => Or.inr (Or.inr ⟨t,rfl⟩)

private theorem oldInj : Injective (old T m) := by
  rintro (r|u) (s|v) <;> simp [old]

private theorem oldEq {v w : R⊕U} : old T m v = old T m w ↔ v = w := (oldInj T m).eq_iff

private theorem interOldNe (e : T.edgeSet) (i : Fin m) (z : R⊕U) :
    inter T m e i ≠ old T m z := by cases z <;> simp [inter,old]

private theorem interEq {e f : T.edgeSet} {i j : Fin m} :
    inter T m e i = inter T m f j ↔ e=f ∧ i=j := by simp [inter]

private theorem ptInj (e : T.edgeSet) : Injective (pt T c m e) := by
  intro i j hh
  have hne := (adj_src_dst T c e).ne
  rcases finPositions i with rfl | rfl | ⟨a,rfl⟩ <;> rcases finPositions j with rfl | rfl | ⟨b,rfl⟩ <;>
    simp_all [oldEq,interOldNe,Ne.symm (interOldNe T m _ _ _),interEq,Ne.symm hne]

private theorem ptMidEq {e f : T.edgeSet} {i j : Fin (m+2)} (hi₁ : 0 < i.val) (hi₂ : i.val < m+1)
    (h : pt T c m e i = pt T c m f j) : e=f := by
  rcases finPositions i with rfl | rfl | ⟨a,rfl⟩
  · simp at hi₁
  · simp at hi₂
  rcases finPositions j with rfl | rfl | ⟨b,rfl⟩ <;> simp_all [interOldNe,interEq]

private theorem ptEndsInj : Injective (fun e : T.edgeSet => s(pt T c m e 0, pt T c m e (Fin.last (m+1)))) := by
  intro e f hef
  simp only [pt_zero,pt_last,Sym2.eq_iff,oldEq] at hef
  apply Subtype.ext
  rw [← mk_src_dst T c e, ← mk_src_dst T c f, Sym2.eq_iff]
  exact hef

private theorem hubNeOld (b : Bool) (v : R⊕U) : hub T m b ≠ old T m v := by cases v <;> simp [hub,old]
private theorem hubNePt (b : Bool) (e : T.edgeSet) (j : Fin (m+2)) : hub T m b ≠ pt T c m e j := by
  rcases finPositions j with rfl | rfl | ⟨j,rfl⟩
  · simpa only [pt_zero] using hubNeOld T m b (src T c e)
  · simpa only [pt_last] using hubNeOld T m b (dst T c e)
  · simp [hub,inter]

theorem edgeMap_injective : Injective (edgeMap T c m) := by
  apply Sum.elim_injective.mpr
  refine ⟨?_,namedSegments_injective (pt T c m) (ptInj T c m) (ptMidEq T c m) (fun _ => ptEndsInj T c m),?_⟩
  · intro u v h
    rcases Sym2.eq_iff.mp h with ⟨_, hh⟩ | ⟨hh,_⟩
    · exact Sum.inr.inj (oldInj T m hh)
    · exact (hubNeOld T m _ _ hh).elim
  · rintro u ⟨e,i⟩ hh
    rcases Sym2.eq_iff.mp hh with ⟨hh,_⟩ | ⟨hh,_⟩ <;> exact hubNePt T c m _ _ _ hh

theorem edgeMap_not_isDiag (p : EdgeIdx T m) : ¬(edgeMap T c m p).IsDiag := by
  rcases p with u | ⟨e,i⟩
  · exact Sym2.mk_isDiag_iff.not.mpr (hubNeOld T m _ _)
  · apply Sym2.mk_isDiag_iff.not.mpr
    intro h
    have := congrArg Fin.val (ptInj T c m e h)
    simp at this

theorem edgeSet_graph : (graph T c m).edgeSet = Set.range (edgeMap T c m) := by
  rw [graph,edgeSet_fromEdgeSet]
  ext x
  constructor
  · exact fun h => h.1
  · rintro ⟨a,rfl⟩
    exact ⟨⟨_,rfl⟩,edgeMap_not_isDiag T c m a⟩

/-- Each old edge contributes `m+1` segments; each old nonroot contributes one anchor edge. -/
theorem natCard_edgeSet_graph [Finite R] [Finite U] :
    Nat.card (graph T c m).edgeSet = (m+1)*Nat.card T.edgeSet + Nat.card U := by
  rw [edgeSet_graph, Nat.card_range_of_injective (edgeMap_injective T c m)]
  simp [EdgeIdx,Nat.card_sum,Nat.card_prod,Nat.mul_comm,Nat.add_comm]

end Erdos571.Anchor
