import FormalConjecturesUtil

/-! # A maximal even subgraph leaves a forest -/

open SimpleGraph
namespace Erdos184

section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
open scoped Classical in
lemma even_degree_cycle_spanning {u : V} {p : G.Walk u u} (hp : p.IsCycle) (v : V) :
    Even (p.toSubgraph.spanningCoe.degree v) := by
  classical
  by_cases h : (p.toSubgraph.spanningCoe.neighborSet v).Nonempty
  · have hcard := hp.isCycles_spanningCoe_toSubgraph h
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, hcard]
    decide
  · have h0 := Set.not_nonempty_iff_eq_empty.mp h
    rw [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, h0]
    simp

open scoped Classical in
lemma acyclic_edge_card_le (h : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h' => simpa using G.card_edgeFinset_le_card_choose_two
  | inr h' =>
    obtain ⟨T, hT, _, ht⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic (le_top (a := G)) h
    have hc := ht.card_edgeFinset
    have hle := Finset.card_le_card (edgeFinset_mono hT)
    omega

open scoped Classical in
set_option maxHeartbeats 2000000 in
lemma exists_even_subgraph_acyclic : ∃ E : SimpleGraph V, E ≤ G ∧ (∀ v, Even (E.degree v)) ∧
    (G \ E).IsAcyclic := by
  classical
  let Q : SimpleGraph V → Prop := fun E ↦ E ≤ G ∧ ∀ v, Even (E.degree v)
  have h0 : Q ⊥ := ⟨bot_le, by simp [SimpleGraph.degree]⟩
  obtain ⟨E, _, hE⟩ := Finite.exists_le_maximal h0
  refine ⟨E, hE.1.1, hE.1.2, ?_⟩
  intro u p hp
  let C := p.toSubgraph.spanningCoe
  have hcle : C ≤ G \ E := p.toSubgraph.spanningCoe_le
  have hdis : Disjoint E C := disjoint_sdiff_self_right.mono_right hcle
  have hs : Q (E ⊔ C) := by
    refine ⟨sup_le hE.1.1 (hcle.trans sdiff_le), fun v ↦ ?_⟩
    have he : Even (E.degree v) := hE.1.2 v
    have hc : Even (C.degree v) := even_degree_cycle_spanning hp v
    simp only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] at he hc ⊢
    rw [neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hdis v)]
    exact he.add hc
  have hle := hE.2 hs (show E ≤ E ⊔ C from le_sup_left)
  have : C ≤ E := le_sup_right.trans hle
  exact (hdis this le_rfl) (show C.Adj u p.snd from p.toSubgraph_adj_snd hp.not_nil)

open scoped Classical in
lemma exists_large_even_subgraph : ∃ E : SimpleGraph V, E ≤ G ∧ (∀ v, Even (E.degree v)) ∧
    (G \ E).edgeFinset.card ≤ Fintype.card V := by
  classical
  obtain ⟨E, he, hev, ha⟩ := exists_even_subgraph_acyclic (G := G)
  refine ⟨E, he, hev, ?_⟩
  simpa only [edgeFinset, Set.toFinset_card, Set.fintypeCard_eq_ncard] using acyclic_edge_card_le ha
end

end Erdos184
