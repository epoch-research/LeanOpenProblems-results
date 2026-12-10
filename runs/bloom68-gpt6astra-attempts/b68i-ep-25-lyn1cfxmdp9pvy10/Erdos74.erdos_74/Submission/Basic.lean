import FormalConjecturesUtil

/-!
Auxiliary notions for the edge-bipartization bound.  All graph-theoretic
arguments in the auxiliary files are independent of the conjecture.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- All closed walks up to the specified length are even. -/
def ShortOddFree (G : SimpleGraph V) (L : ℕ) : Prop :=
  ∀ (v : V) (w : G.Walk v v), w.length ≤ L → Even w.length

/-- A rational labeling whose edge differences are close to odd integers. -/
def ApproxColor (G : SimpleGraph V) (ε : ℚ) : Prop :=
  ∃ p : V → ℚ, ∀ u v, G.Adj u v →
    ∃ z : ℤ, |p v - p u - (2 * (z : ℚ) + 1)| ≤ ε

/-- The local deletion condition used in the finite argument. -/
def SmallBipartizations (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (A : G.Subgraph), A.verts.Finite →
    A.verts.ncard ≤ 2 ^ (16 * k ^ 2) →
    ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.ncard < k ∧
      (A.deleteEdges E).coe.IsBipartite

end Erdos74Proof
