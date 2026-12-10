import FormalConjecturesUtil

/-! # The cardinal bound for a cycle/edge decomposition. -/

namespace EG
open SimpleGraph
open scoped Classical in
def Fits {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset G.Subgraph,
    (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
    IsDecomposition G D ∧ D.card ≤ k
end EG
