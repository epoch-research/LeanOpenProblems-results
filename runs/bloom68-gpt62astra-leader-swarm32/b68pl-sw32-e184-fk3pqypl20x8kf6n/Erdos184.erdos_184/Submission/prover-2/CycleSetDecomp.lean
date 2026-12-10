import FormalConjecturesUtil

/-! # Passing from cycle walks to cycle subgraphs in edge partitions -/

namespace Erdos184.Tools
open SimpleGraph
open scoped Classical

/-- A simple cycle walk gives a connected, regular, degree-two subgraph on its support. -/
theorem walk_cycle_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (h : p.IsCycle) :
    p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2 := by
  classical
  refine ⟨p.toSubgraph_connected.coe, fun v ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, ← Nat.card_eq_fintype_card]
  exact h.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.2)

/-- A finite indexed family of cycle walks whose traversed edges partition `G` produces
a decomposition into no more cycle subgraphs than the number of indices. -/
theorem decomposition_of_cycleFamily {V : Type*} [Fintype V] {G : SimpleGraph V}
    {I : Type*} [Fintype I] (c : I → Cycle G)
    (hpair : Pairwise (fun i j ↦ Disjoint (c i).walk.edgeSet (c j).walk.edgeSet))
    (hcov : (⋃ i, (c i).walk.edgeSet) = G.edgeSet) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      IsDecomposition G D ∧ D.card ≤ Fintype.card I := by
  classical
  let q := fun i ↦ (c i).walk.toSubgraph
  let D := Finset.univ.image q
  refine ⟨D, ?_, ⟨?_, ?_⟩, by simpa [D] using (Finset.card_image_le (s := Finset.univ) (f := q))⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact walk_cycle_subgraph (c i).isCycle
  · intro H hH J hJ hneq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
    simpa [q, Function.onFun] using hpair (ne_of_apply_ne q hneq)
  · simpa [D, q] using hcov

end Erdos184.Tools
