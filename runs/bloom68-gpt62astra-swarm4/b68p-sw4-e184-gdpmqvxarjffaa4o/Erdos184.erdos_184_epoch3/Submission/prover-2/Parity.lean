import FormalConjecturesUtil

/-! # Reduction of cycle-and-edge decomposition to graphs with even vertex degrees -/

open SimpleGraph
namespace Erdos184

variable {V : Type*} [Fintype V]

open scoped Classical in
theorem card_le_of_acyclic (G : SimpleGraph V) (hG : G.IsAcyclic) :
    G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => simp [SimpleGraph.edgeFinset]
  | inr h =>
    obtain ⟨T, hFT, -, hT⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hG
    exact (Finset.card_le_card (edgeFinset_mono hFT)).trans (by have := hT.card_edgeFinset; omega)

omit [Fintype V] in
theorem degree_eq_ncard (H : SimpleGraph V) (v : V) [Fintype (H.neighborSet v)] :
    H.degree v = (H.neighborSet v).ncard := by
  rw [← H.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]

omit [Fintype V] in
theorem ecard_eq_ncard (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeFinset.card = H.edgeSet.ncard := by
  rw [H.edgeFinset_card, Set.fintypeCard_eq_ncard]

open scoped Classical in
theorem even_degrees_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    (w : V) : Even (p.toSubgraph.spanningCoe.degree w) := by
  classical
  rw [degree_eq_ncard]
  by_cases h : (p.toSubgraph.spanningCoe.neighborSet w).Nonempty
  · rw [hp.isCycles_spanningCoe_toSubgraph h]; decide
  · rw [Set.not_nonempty_iff_eq_empty.mp h]; simp

private theorem exists_even_subgraph_aux (G : SimpleGraph V) :
    ∃ H ≤ G, (∀ v, Even (H.neighborSet v).ncard) ∧ (G \ H).edgeSet.ncard ≤ Fintype.card V := by
  classical
  by_cases hac : G.IsAcyclic
  · refine ⟨⊥, bot_le, ?_, ?_⟩
    · intro v; simp
    · simpa [← ecard_eq_ncard G] using card_le_of_acyclic G hac
  · simp only [IsAcyclic, not_forall, Classical.not_not] at hac
    obtain ⟨u, p, hp⟩ := hac
    let C := p.toSubgraph.spanningCoe
    have hC : C ≤ G := p.toSubgraph.spanningCoe_le
    have htr : C.Adj u p.snd := p.toSubgraph_adj_snd hp.not_nil
    have hlt : (G \ C) < G := by
      refine lt_of_le_not_ge sdiff_le fun h ↦ ?_
      exact ((sdiff_adj ..).mp (h (hC htr))).2 htr
    obtain ⟨H', hH', hHe, hcard⟩ := exists_even_subgraph_aux (G \ C)
    have hdis : Disjoint H' C := disjoint_sdiff_self_left.mono_left hH'
    refine ⟨H' ⊔ C, sup_le (le_trans hH' sdiff_le) hC, ?_, ?_⟩
    · intro w
      rw [neighborSet_sup, Set.ncard_union_eq (disjoint_neighborSet.mpr hdis w)]
      exact (hHe w).add (by simpa only [degree_eq_ncard] using even_degrees_cycle hp w)
    · simpa only [sdiff_sdiff_left, sup_comm C H'] using hcard
termination_by G.edgeSet.ncard
decreasing_by exact Set.ncard_lt_ncard (edgeSet_strict_mono hlt)

open scoped Classical in
theorem exists_even_subgraph (G : SimpleGraph V) :
    ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧ (G \ H).edgeFinset.card ≤ Fintype.card V := by
  simpa only [degree_eq_ncard, ecard_eq_ncard] using exists_even_subgraph_aux G

end Erdos184
