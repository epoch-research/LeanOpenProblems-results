import Submission.Profile
import Submission.Budget

/-!
# The global coloring consequence

The slow edge-deletion budget forces three-colorability, first on every
finite subgraph by the multiscale construction, then globally by compactness.
-/

namespace Erdos74Proof

open SimpleGraph

universe u
variable {V : Type u}

/-- The slowly diverging budget is incompatible with infinite chromatic number. -/
theorem colorable_of_slowBudget (G : SimpleGraph V)
    (h : ∀ s : Finset V, ∃ E : Finset (Sym2 V),
      E.card ≤ slowBudget s.card ∧
        ColorOn (G.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2) :
    G.Colorable 3 := by
  classical
  apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
  intro A hA
  have hfinite : ∀ ⦃v w⦄, A.spanningCoe.Adj v w →
      v ∈ hA.toFinset ∧ w ∈ hA.toFinset := by
    intro v w hvw
    exact ⟨by simpa using A.edge_vert hvw,
      by simpa using A.edge_vert (A.adj_symm hvw)⟩
  have hbudget : ∀ s : Finset V, ∃ E : Finset (Sym2 V),
      E.card ≤ slowBudget s.card ∧
        ColorOn (A.spanningCoe.deleteEdges (E : Set (Sym2 V))) (s : Set V) 2 := by
    intro s
    obtain ⟨E, hE, hc⟩ := h s
    exact ⟨E, hE, hc.mono (SimpleGraph.deleteEdges_mono A.spanningCoe_le) Set.Subset.rfl⟩
  have hc := colorOn_of_local_edgecovers A.spanningCoe hA.toFinset hfinite
    (local_edgecovers_of_budget A.spanningCoe hbudget)
  exact ((colorOn_univ_iff.mp hc).of_hom A.coeEmbeddingSpanningCoe.toHom).some

end Erdos74Proof
