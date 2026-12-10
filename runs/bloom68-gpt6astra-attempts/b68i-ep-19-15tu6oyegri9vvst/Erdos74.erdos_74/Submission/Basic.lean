import FormalConjecturesUtil

/-!
Auxiliary definitions for a multiscale obstruction to almost bipartite graphs.
All deletion sets below are finite sets of actual vertex pairs; no finiteness
assumption on the ambient vertex type is needed.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- No odd closed walk of length at most `L`. -/
def ShortOddFree (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ v (p : G.Walk v v), p.length ≤ L → Even p.length

/-- Closed radius-`r` neighborhood of a finite set, defined using walks. -/
def Near (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Set V :=
  {v | ∃ s ∈ S, ∃ p : G.Walk v s, p.length ≤ r}


/-- A deliberately generous odd-walk bound for a union of `s` radius-`r` balls. -/
def ballBound (s r : ℕ) : ℕ := 2 * (s + 1) * (2 * r + 1) + 1

/-- At stage `i`, at most `i` short-cycle hitting edges will be needed. -/
def scale (i : ℕ) : ℕ := ballBound ((i + 1) * (i + 2)) (i + 1)

/-- The graph induced on `S` can be made bipartite by at most `r` edge deletions. -/
def Repairable (G : SimpleGraph V) (S : Finset V) (r : ℕ) : Prop :=
  ∃ D : Finset (Sym2 V), D.card ≤ r ∧
    ((G.deleteEdges (D : Set (Sym2 V))).induce (S : Set V)).Colorable 2

/-- A branching-tree bound for certificates of failure to hit short odd walks. -/
def certificateBound (L r : ℕ) : ℕ := (L + 1) ^ (r + 1)

end Erdos74Proof
