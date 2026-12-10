import FormalConjecturesUtil

/-! A rooted length-two path with nonroot vertices in both bipartition classes. -/

namespace Erdos571.BaseRooted11

open SimpleGraph Finset

abbrev Vertex := Bool ⊕ Unit

def graph : SimpleGraph Vertex := completeBipartiteGraph Bool Unit

instance : DecidableRel graph.Adj := by
  intro u v
  dsimp [graph, completeBipartiteGraph]
  infer_instance

def root : Vertex := Sum.inl false

def roots : Finset Vertex := {root}

theorem roots_nonempty : roots.Nonempty := by simp [roots]

theorem roots_independent : graph.IsIndepSet (roots : Set Vertex) := by
  intro u hu v hv huv
  simp only [roots, Finset.mem_coe, mem_singleton] at hu hv
  exact (huv (hu.trans hv.symm)).elim

theorem no_left_edges (a b : Bool) : ¬graph.Adj (.inl a) (.inl b) := by
  simp [graph]

theorem no_right_edges (a b : Unit) : ¬graph.Adj (.inr a) (.inr b) := by
  simp [graph]

theorem bipartite : graph.IsBipartite := by
  simpa [graph] using (SimpleGraph.CompleteBipartiteGraph.bicoloring Bool Unit).colorable

theorem connected : graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable graph).mpr
  refine ⟨Sum.inr (), ?_⟩
  intro v
  cases v with
  | inl b => exact SimpleGraph.Adj.reachable (by simp [graph])
  | inr u => cases u; exact SimpleGraph.Reachable.refl _

theorem edge_card : graph.edgeFinset.card = 2 := by decide

theorem vertex_card : Fintype.card Vertex = 3 := by decide

theorem nonroot_card : (univ \ roots).card = 2 := by decide

theorem root_card : roots.card = 1 := by decide

theorem isTree : graph.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨connected, ?_⟩
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet, edge_card]
  rw [Nat.card_eq_fintype_card, vertex_card]

theorem left_nonroot : ∃ a : Bool, Sum.inl a ∉ roots := by
  exact ⟨true, by decide⟩

theorem right_nonroot : ∃ b : Unit, Sum.inr b ∉ roots := by
  exact ⟨(), by decide⟩

theorem no_isolated : ∀ v : Vertex, ∃ w, graph.Adj v w := by
  intro v
  cases v with
  | inl b => exact ⟨Sum.inr (), by simp [graph]⟩
  | inr u => exact ⟨Sum.inl false, by simp [graph]⟩

/-- The balancedness inequality, in the exact natural-number form used by
`BalancedUnion.HasDensity`. -/
theorem balanced : ∀ X : Finset Vertex, X ⊆ univ \ roots →
    2 * X.card ≤ 2 * (graph.edgeFinset.filter (fun e => ∃ v ∈ X, v ∈ e)).card := by
  decide

end Erdos571.BaseRooted11

