import FormalConjecturesUtil

/-! # Local edge-bipartization bounds -/

open SimpleGraph

namespace E74

/-- Every finite set spans a graph admitting a small edge bipartization. -/
def LocalDel {V : Type*} (f : ℕ → ℕ) (G : SimpleGraph V) : Prop :=
  ∀ W : Finset V, ∃ D : Finset (Sym2 V), D.card ≤ f W.card ∧
    ((G.deleteEdges (D : Set (Sym2 V))).induce (W : Set V)).IsBipartite

end E74
