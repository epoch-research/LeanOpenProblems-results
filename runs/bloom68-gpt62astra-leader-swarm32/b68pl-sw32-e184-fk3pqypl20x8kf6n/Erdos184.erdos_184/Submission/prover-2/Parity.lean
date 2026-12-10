import FormalConjecturesUtil
open SimpleGraph
open scoped Classical
namespace Erdos184
variable {V : Type*} [Fintype V]
lemma forest_edge_bound {G : SimpleGraph V} (h : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have : G = ⊥ := le_antisymm (fun x => isEmptyElim x) bot_le
    simp [this]
  | inr hV =>
    obtain ⟨T, hGT, -, ht⟩ := (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic
        (show G ≤ (completeGraph V) from le_top) h
    exact (Finset.card_mono (edgeFinset_mono hGT)).trans (by have := ht.card_edgeFinset; omega)
lemma forest_edge_bound_ncard {G : SimpleGraph V} (h : G.IsAcyclic) : G.edgeSet.ncard ≤ Fintype.card V := by
  rw [← Set.fintypeCard_eq_ncard, ← G.edgeFinset_card]
  exact forest_edge_bound h
omit [Fintype V] in
lemma degree_of_disjoint_sup (G H : SimpleGraph V) (h : Disjoint G H) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet v)] [Fintype ((G ⊔ H).neighborSet v)] :
    (G ⊔ H).degree v = G.degree v + H.degree v := by
  classical
  simp only [← card_neighborFinset_eq_degree, neighborFinset_sup_of_disjoint v h,
    Finset.card_disjUnion]
omit [Fintype V] in
lemma IsCycles_even {H : SimpleGraph V} (hH : H.IsCycles) (v : V) [Fintype (H.neighborSet v)] : Even (H.degree v) := by
  classical
  by_cases h : (H.neighborSet v).Nonempty
  · have hn := hH h
    have hdeg : H.degree v = 2 := by rwa [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
    simp [hdeg]
  · rw [← card_neighborSet_eq_degree]
    simp [Set.not_nonempty_iff_eq_empty.mp h]
theorem exists_even_subgraph_forest (G : SimpleGraph V) :
    ∃ H ≤ G, (∀ v, Even (H.degree v)) ∧ (G \ H).IsAcyclic := by
  classical
  let P (H : SimpleGraph V) := H ≤ G ∧ ∀ v, Even (H.degree v)
  have botP : P ⊥ := ⟨bot_le, fun _ => by simp⟩
  obtain ⟨H, -, hH⟩ := Finite.exists_le_maximal botP
  refine ⟨H, hH.prop.1, hH.prop.2, ?_⟩
  intro v p hp
  let C := p.toSubgraph.spanningCoe
  have hC : C ≤ G \ H := p.toSubgraph.spanningCoe_le
  have hD : Disjoint C H := (show Disjoint (G \ H) H by exact disjoint_sdiff_self_left).mono_left hC
  have hHC : P (H ⊔ C) := ⟨sup_le hH.prop.1 (hC.trans sdiff_le), fun v => by
    rw [@degree_of_disjoint_sup _ H C hD.symm v _ _]
    exact (hH.prop.2 v).add (IsCycles_even hp.isCycles_spanningCoe_toSubgraph v)⟩
  have hCH : C ≤ H := (hH.eq_of_le hHC le_sup_left) ▸ le_sup_right
  have hC0 : C = ⊥ := (hD.mono_right hCH).eq_bot_of_self
  have hempty : p.edgeSet = ∅ := by
    calc
      p.edgeSet = C.edgeSet := by simp [C, Subgraph.edgeSet_spanningCoe]
      _ = ∅ := by simp [hC0]
  exact hp.not_nil (Walk.edges_eq_nil.mp (List.eq_nil_iff_forall_not_mem.mpr
    (fun e he => (Set.eq_empty_iff_forall_notMem.mp hempty) e he)))
end Erdos184
