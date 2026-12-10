import Submission.RLRoute
import Submission.RootedPower

/-! # The rooted short-pole construction

The poles are roots. Old roots keep their status, each old nonroot is adjacent
to its pole, and each edge of the old template is now a length-`L` chain.
The normalized graph is simply the raw graph with each shore of the root/private
distinction enumerated using the prescribed vertex count (not the bipartition).
-/

namespace Erdos571.ShortTemplate
open SimpleGraph

variable {r a : ℕ}
abbrev Vtx (r a : ℕ) := Fin r ⊕ Fin a
variable (T : SimpleGraph (Vtx r a))
abbrev Root (r : ℕ) := Fin r ⊕ Bool
abbrev Priv (L : ℕ) := Fin a ⊕ (T.edgeSet × Fin (L-1))
abbrev Raw (L : ℕ) := Root r ⊕ Priv T L

/-- The count of new nonroots, including new vertices along all edge chains. -/
noncomputable def newA (L : ℕ) : ℕ := a + (L-1)*Nat.card T.edgeSet

variable {T} {L : ℕ}

def old : Vtx r a → Raw T L
  | .inl v => .inl (.inl v)
  | .inr v => .inr (.inl v)

def pole (b : Bool) : Raw T L := .inl (.inr b)

def wire (e : T.edgeSet) (i : Fin (L-1)) : Raw T L := .inr (.inr (e,i))

variable (T) (side : Vtx r a → Bool) (L)
/-- Vertex of the chain that replaces an edge. -/
noncomputable def chain (e : T.edgeSet) (i : Fin (L+1)) : Raw T L :=
  if h : i.val = 0 then old (rlLeft T side e) else
  if h' : i.val = L then old (rlRight T side e) else wire e ⟨i.val-1, by omega⟩

abbrev Label := (T.edgeSet × Fin L) ⊕ Fin a

noncomputable def ends : Label T L → Raw T L × Raw T L
  | .inl (e,i) => (chain T L side e i.castSucc, chain T L side e i.succ)
  | .inr v => (pole (side (.inr v)), old (.inr v))

noncomputable def symEdge (i : Label T L) : Sym2 (Raw T L) :=
  s((ends T L side i).1, (ends T L side i).2)

noncomputable def graph : SimpleGraph (Raw T L) :=
  SimpleGraph.fromEdgeSet (Set.range (symEdge T L side))

@[simp] theorem chain_zero (e : T.edgeSet) : chain T L side e 0 = old (rlLeft T side e) := by
  simp [chain]
@[simp] theorem chain_last (hL : 0 < L) (e : T.edgeSet) :
    chain T L side e (Fin.last L) = old (rlRight T side e) := by
  simp [chain, Nat.ne_of_gt hL]
@[simp] theorem chain_middle (e : T.edgeSet) (i : Fin (L-1)) :
    chain T L side e ⟨i.val+1,by omega⟩ = wire e i := by
  simp [chain, show i.val+1 ≠ L by omega]

/-- The exact numbers of vertices in the two classes determine the renumbering. -/
noncomputable def rootEq (r : ℕ) : Root r ≃ Fin (r+2) := Fintype.equivFinOfCardEq (by simp [Root])
noncomputable def privEq : Priv T L ≃ Fin (newA T L) := by
  classical
  apply Fintype.equivFinOfCardEq
  simp [Priv,newA,Nat.card_eq_fintype_card,Nat.mul_comm]
noncomputable def normEq : Raw T L ≃ Vtx (r+2) (newA T L) := Equiv.sumCongr (rootEq r) (privEq T L)
noncomputable def normGraph : SimpleGraph (Vtx (r+2) (newA T L)) :=
  (graph T L side).map (normEq T L).toEmbedding

end Erdos571.ShortTemplate
