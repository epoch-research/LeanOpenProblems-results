import FormalConjecturesUtil

/-!
# Even subgraphs with a forest remainder

A maximal even spanning subgraph leaves no cycle in its edge complement:
adding such a cycle would preserve even degrees and strictly enlarge the subgraph.
-/

namespace EG

open SimpleGraph

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- The edges of a simple cycle give degree two on its support and zero elsewhere. -/
private theorem even_degree_cycle {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (v : V) : Even (p.toSubgraph.spanningCoe.degree v) := by
  rw [Subgraph.degree_spanningCoe]
  by_cases hv : v ∈ p.toSubgraph.verts
  · rw [Subgraph.degree, Set.fintypeCard_eq_ncard,
      hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hv)]
    exact even_two
  · rw [Subgraph.degree_of_notMem_verts hv]
    exact Even.zero

open scoped Classical in
/-- An even spanning subgraph can be chosen so that the remaining edges form a forest. -/
theorem exists_even_subgraph_acyclic_sdiff (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, Even (H.degree v)) ∧ (G \ H).IsAcyclic := by
  let S : Set (SimpleGraph V) := {H | H ≤ G ∧ ∀ v, Even (H.degree v)}
  have hne : S.Nonempty := ⟨⊥, bot_le, fun v ↦ by simp⟩
  obtain ⟨H, hmax⟩ := S.toFinite.exists_maximal hne
  obtain ⟨hHG, hEven⟩ : H ≤ G ∧ ∀ v, Even (H.degree v) := hmax.prop
  refine ⟨H, hHG, hEven, ?_⟩
  intro v p hp
  let C := p.toSubgraph.spanningCoe
  have hCK : C ≤ G \ H := p.toSubgraph.spanningCoe_le
  have hd : Disjoint H C := disjoint_sdiff_self_right.mono_right hCK
  have hmem : H ⊔ C ∈ S := by
    refine ⟨sup_le hHG (hCK.trans sdiff_le), fun w ↦ ?_⟩
    rw [degree, neighborFinset_sup,
      Finset.card_union_of_disjoint (disjoint_neighborFinset_of_disjoint H C w hd)]
    exact (hEven w).add (even_degree_cycle hp w)
  have hCH : C ≤ H := le_sup_right.trans (hmax.le_of_ge hmem le_sup_left)
  have he : C.Adj v p.snd := p.toSubgraph_adj_snd hp.not_nil
  exact (hCK he).2 (hCH he)

open scoped Classical in
/-- Extend the forest to a spanning tree of the complete graph when `V` is nonempty. -/
private theorem forest_card_edgeFinset_le {K : SimpleGraph V} (hK : K.IsAcyclic) :
    K.edgeFinset.card ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simpa using K.card_edgeFinset_le_card_choose_two
  · obtain ⟨T, hKT, _, hT⟩ :=
      connected_top.exists_isTree_le_of_le_of_isAcyclic (H := K) le_top hK
    calc
      K.edgeFinset.card ≤ T.edgeFinset.card := Finset.card_le_card (edgeFinset_mono hKT)
      _ ≤ T.edgeFinset.card + 1 := Nat.le_succ _
      _ = Fintype.card V := hT.card_edgeFinset

open scoped Classical in
/-- Split a finite graph into an even subgraph and at most `Fintype.card V` leftover edges. -/
theorem exists_even_remainder (G : SimpleGraph V) :
    ∃ H K : SimpleGraph V, H ⊔ K = G ∧ Disjoint H K ∧
      (∀ v, Even (H.degree v)) ∧ K.edgeFinset.card ≤ Fintype.card V := by
  obtain ⟨H, hHG, hEven, hForest⟩ := exists_even_subgraph_acyclic_sdiff G
  exact ⟨H, G \ H, sup_sdiff_cancel_right hHG, disjoint_sdiff_self_right, hEven,
    forest_card_edgeFinset_le hForest⟩

end EG
