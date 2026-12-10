import FormalConjecturesUtil

namespace Erdos184Aux
open SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V]
/-- An allowable member of a cycle-edge partition. -/
def GoodPiece {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- Partition bound allowing an arbitrary natural budget. -/
def HasPack (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph, (∀ H ∈ D, GoodPiece H) ∧ IsDecomposition G D ∧ D.card ≤ k
end Erdos184Aux
