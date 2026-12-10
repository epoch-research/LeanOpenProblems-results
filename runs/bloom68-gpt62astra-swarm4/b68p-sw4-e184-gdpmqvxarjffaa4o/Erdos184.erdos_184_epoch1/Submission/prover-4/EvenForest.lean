import FormalConjecturesUtil

/-!
# An even subgraph with few edges left over

Choose an inclusion-maximal even-degree spanning subgraph `H` of `G`. Its
edge complement in `G` must be acyclic: adjoining any residual cycle would
preserve even degrees and strictly enlarge `H`. For nonempty `V`, the residual
forest is contained in a spanning tree of the complete graph on `V`.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- The spanning graph of a cycle has degree two on the cycle and zero off it. -/
private theorem even_cycle_degree [Fintype V] {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (v : V) [Fintype (c.toSubgraph.spanningCoe.neighborSet v)] :
    Even (c.toSubgraph.spanningCoe.degree v) := by
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ c.support
  · rw [Subgraph.degree, Set.fintypeCard_eq_ncard, hc.ncard_neighborSet_toSubgraph_eq_two hv]
    exact ⟨1, rfl⟩
  · rw [Subgraph.degree_of_notMem_verts (fun h => hv (c.mem_verts_toSubgraph.mp h))]
    exact ⟨0, rfl⟩

private theorem degree_sup_of_disjoint {H K : SimpleGraph V} (hd : Disjoint H K) (v : V)
    [Fintype (H.neighborSet v)] [Fintype (K.neighborSet v)] [Fintype ((H ⊔ K).neighborSet v)] :
    (H ⊔ K).degree v = H.degree v + K.degree v := by
  simp only [SimpleGraph.degree, neighborFinset_sup_of_disjoint v hd, Finset.card_disjUnion]

/-- Embed a forest on a nonempty vertex type in a spanning tree of the complete graph. -/
private theorem forest_card_le [Fintype V] {F : SimpleGraph V} [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact F.card_edgeFinset_le_card_choose_two.trans (by simp)
  · obtain ⟨T, hFT, _, hT⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic (H := F) le_top hF
    rw [← hT.card_edgeFinset]
    exact (Finset.card_le_card (edgeFinset_mono hFT)).trans (Nat.le_succ _)

/-- Deleting at most `Fintype.card V` edges leaves a spanning subgraph with all degrees even. -/
theorem exists_even_subgraph_card_sdiff_le [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ G' : SimpleGraph V, G' ≤ G ∧ (∀ v, Even (G'.degree v)) ∧
      (G.edgeFinset \ G'.edgeFinset).card ≤ Fintype.card V := by
  classical
  let good (H : SimpleGraph V) : Prop := H ≤ G ∧ ∀ v, Even (H.degree v)
  have hbot : good ⊥ := ⟨bot_le, fun v => by simp⟩
  obtain ⟨H, _, hmax⟩ := Finite.exists_le_maximal hbot
  have hacyc : (G \ H).IsAcyclic := by
    intro u c hc
    let C := c.toSubgraph.spanningCoe
    have hC : C ≤ G \ H := c.toSubgraph.spanningCoe_le
    have hd : Disjoint H C := disjoint_sdiff_self_right.mono_right hC
    have hsup : good (H ⊔ C) := by
      refine ⟨sup_le hmax.prop.1 (hC.trans sdiff_le), fun v => ?_⟩
      rw [degree_sup_of_disjoint hd]
      exact (hmax.prop.2 v).add (even_cycle_degree hc v)
    have hCH : C ≤ H := le_sup_right.trans (hmax.le_of_ge hsup le_sup_left)
    have he : C.Adj u c.snd := c.toSubgraph_adj_snd hc.not_nil
    exact (hC he).2 (hCH he)
  refine ⟨H, hmax.prop.1, hmax.prop.2, ?_⟩
  rw [← edgeFinset_sdiff]
  exact forest_card_le hacyc

end EG184

#print axioms EG184.exists_even_subgraph_card_sdiff_le
