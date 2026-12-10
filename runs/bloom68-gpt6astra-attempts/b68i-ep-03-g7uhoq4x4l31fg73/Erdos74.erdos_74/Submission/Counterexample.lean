import Submission.LocalColoring
import Submission.Budget
import Submission.GraphTransfers

/-!
# The divergent counterexample budget

The function `budget` tends to infinity, but its hereditary edge-bipartization
bound forces three-colorability, even for infinite graphs.
-/

namespace Erdos74Counterexample

open SimpleGraph

universe u
variable {V : Type u}

/-- The inverse threshold excludes every finite obstruction. -/
theorem sparse_of_budget [Fintype V] (G : SimpleGraph V)
    (hG : ∀ S : Finset V, CutBound (onSet G S) (budget S.card)) : Sparse G := by
  intro t ht S hS
  exact (hG S).mono (by have := budget_lt ht hS; omega)

/-- The counterexample budget forces three-colorability in every finite graph. -/
theorem colorable_three_of_budget [Fintype V] (G : SimpleGraph V)
    (hG : ∀ S : Finset V, CutBound (onSet G S) (budget S.card)) : G.Colorable 3 :=
  sparse_colorable_three G (sparse_of_budget G hG)

/-- The same conclusion holds in arbitrary vertex universes, by finite coloring compactness. -/
theorem colorable_three_of_subgraph_deletions (G : SimpleGraph V)
    (hG : ∀ A : G.Subgraph, A.verts.Finite →
      ∃ E : Set (Sym2 V), E ⊆ A.edgeSet ∧ E.Finite ∧
        E.ncard ≤ budget A.verts.ncard ∧ (A.deleteEdges E).coe.Colorable 2) :
    G.Colorable 3 := by
  apply colorable_three_of_finite_induced G
  intro S
  apply colorable_three_of_budget
  intro T
  exact cutBound_induce_onSet_of_deletions hG S T

end Erdos74Counterexample
