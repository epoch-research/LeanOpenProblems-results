import FormalConjecturesUtil

/-!
# Cycle walks as connected regular subgraphs

These lemmas translate Mathlib's walk-based cycles into the graph property
used in Erdős problem 184. Compiled by prover-30; all four lemmas audited
with #print axioms, only propext, Classical.choice, Quot.sound.
-/

namespace SimpleGraph
namespace Walk

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}

open scoped Classical in
lemma IsCycle.isRegularOfDegree_coe_toSubgraph {p : G.Walk v v} (hp : p.IsCycle) :
    p.toSubgraph.coe.IsRegularOfDegree 2 := by
  intro u
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard,
    hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp u.property)]

open scoped Classical in
lemma IsCycle.connected_regular_coe_toSubgraph {p : G.Walk v v} (hp : p.IsCycle) :
    p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2 := by
  exact ⟨p.toSubgraph_connected.coe, hp.isRegularOfDegree_coe_toSubgraph⟩

open scoped Classical in
lemma IsTrail.coe_toSubgraph_edgeFinset_card {u w : V} {p : G.Walk u w}
    (hp : p.IsTrail) : p.toSubgraph.coe.edgeFinset.card = p.length := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    p.toSubgraph.image_coe_edgeSet_coe, p.edgeSet_toSubgraph]
  simp only [Walk.edgeSet, ← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

end Walk

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

open scoped Classical in
lemma Connected.exists_cycle_toSubgraph_eq_top (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 2) :
    ∃ v : V, ∃ p : G.Walk v v, p.IsCycle ∧ p.toSubgraph = ⊤ := by
  classical
  obtain ⟨v⟩ := hconn.nonempty
  have hcycles : G.IsCycles := by
    intro u _
    rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hreg u]
  have hn : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hreg v]
    norm_num
  obtain ⟨p, hp, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (by simp) hn
  have hv : p.toSubgraph.verts = Set.univ := by
    rw [hverts]
    ext u
    simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
    exact ConnectedComponent.sound (hconn.preconnected u v)
  refine ⟨v, p, hp, ?_⟩
  apply le_antisymm le_top
  constructor
  · rw [hv]
    exact Set.subset_univ _
  · intro u w hw
    exact (hp.adj_toSubgraph_iff_of_isCycles hcycles (by rw [hv]; trivial) w).mpr hw

end SimpleGraph

