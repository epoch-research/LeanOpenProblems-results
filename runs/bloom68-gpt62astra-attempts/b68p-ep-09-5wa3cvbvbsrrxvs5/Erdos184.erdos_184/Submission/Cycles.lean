import Submission.Setup

/-! Independent checks that the cycle branch represents ordinary simple cycles. -/

namespace Audit184
open SimpleGraph E184Base
open scoped Classical

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Any ordinary cycle in the ambient graph gives a legal part, with precisely its own vertices. -/
theorem walkCycle_piece {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2 := by
  refine ⟨p.toSubgraph_connected.coe, ?_⟩
  intro v
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp v.2)

/-- For a finite simple graph, connected and 2-regular really means a single genuine
simple cycle, with all of the graph's vertices AND edges and no others. -/
theorem cycle_iff_whole_walk (G : SimpleGraph V) :
    (G.Connected ∧ G.IsRegularOfDegree 2) ↔
      ∃ u : V, ∃ p : G.Walk u u, p.IsCycle ∧ p.toSubgraph = ⊤ := by
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨u⟩ := hc.nonempty
    have hcy : G.IsCycles := by
      intro v _
      rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_neighborSet_eq_degree]
      exact hr v
    have hn : (G.neighborSet u).Nonempty :=
      (G.degree_pos_iff_exists_adj u).mp (by rw [hr u]; decide)
    obtain ⟨p, hp, hverts⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (v := u) (c := G.connectedComponentMk u) (by rfl) hn
    have hmem (v : V) : v ∈ p.toSubgraph.verts := by
      rw [hverts, ConnectedComponent.mem_supp_iff]
      exact ConnectedComponent.sound (hc v u)
    refine ⟨u, p, hp, top_le_iff.mp ?_⟩
    exact ⟨fun v _ ↦ hmem v,
      fun {v w} h ↦ (hp.adj_toSubgraph_iff_of_isCycles hcy (hmem v) w).mpr h⟩
  · rintro ⟨u, p, hp, htop⟩
    constructor
    · have htopc : (⊤ : G.Subgraph).coe.Connected := htop ▸ p.toSubgraph_connected.coe
      exact Subgraph.topIso.connected_iff.mp htopc
    · intro v
      have hv : v ∈ p.support := p.mem_verts_toSubgraph.mp (by simp [htop])
      rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
      simpa [htop] using hp.ncard_neighborSet_toSubgraph_eq_two hv

end Audit184
