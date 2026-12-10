import FormalConjecturesUtil

/-! # Packing interface for Erdős–Gallai cycle decomposition -/

namespace Erdos184Prep
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

lemma ncard_edgeSet_eq_card_coe_edgeFinset (H : G.Subgraph) :
    H.edgeSet.ncard = H.coe.edgeFinset.card := by
  classical
  rw [← H.image_coe_edgeSet_coe, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]
  exact Set.ncard_eq_toFinset_card' _

lemma walk_cycle_good {v : V} {p : G.Walk v v} (h : p.IsCycle) :
    p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2 := by
  classical
  refine ⟨p.toSubgraph_connected, fun w ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree]
  have hw := h.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hw

omit [Fintype V] in
lemma exists_subgraph_singleton_edgeSet (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} := by
  induction e using Sym2.ind with | h a b => exact ⟨_, G.edgeSet_subgraphOfAdj (v := a) (w := b) he⟩

lemma complete_packing (D : Finset G.Subgraph)
    (hd : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet)) :
    ∃ E : Finset G.Subgraph,
      (∀ H ∈ E, H ∈ D ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G E ∧
      E.card ≤ D.card + (G.edgeSet \ ⋃ H ∈ D, H.edgeSet).ncard := by
  classical
  let R := G.edgeSet \ ⋃ H ∈ D, H.edgeSet
  let B (e : R) : G.Subgraph := (exists_subgraph_singleton_edgeSet e.val e.property.1).choose
  have hB (e : R) : (B e).edgeSet = {e.val} :=
    (exists_subgraph_singleton_edgeSet e.val e.property.1).choose_spec
  let F := Finset.univ.image B
  refine ⟨D ∪ F, ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with hm | hm
    · exact .inl hm
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hm
      right
      rw [← ncard_edgeSet_eq_card_coe_edgeFinset, hB, Set.ncard_singleton]
  · refine ⟨?_, ?_⟩
    · intro H hH K hK hne
      change H ∈ D ∪ F at hH
      change K ∈ D ∪ F at hK
      change Disjoint H.edgeSet K.edgeSet
      rcases Finset.mem_union.mp hH with hHD | hHF <;> rcases Finset.mem_union.mp hK with hKD | hKF
      · exact hd hHD hKD hne
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hKF
        rw [hB, Set.disjoint_singleton_right]
        exact fun h ↦ e.property.2 <| Set.mem_iUnion₂.mpr ⟨_, hHD, h⟩
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hHF
        rw [hB, Set.disjoint_singleton_left]
        exact fun h ↦ e.property.2 <| Set.mem_iUnion₂.mpr ⟨_, hKD, h⟩
      · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hKF
        obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hHF
        rw [hB, hB, Set.disjoint_singleton_left, Set.mem_singleton_iff]
        exact fun he ↦ hne <| congrArg B (Subtype.ext he)
    · apply Set.Subset.antisymm
      · intro e h
        obtain ⟨H, _, h⟩ := Set.mem_iUnion₂.mp h
        exact H.edgeSet_subset h
      · intro e he
        by_cases h : e ∈ ⋃ H ∈ D, H.edgeSet
        · obtain ⟨H, hH, h⟩ := Set.mem_iUnion₂.mp h
          exact Set.mem_iUnion₂.mpr ⟨H, Finset.mem_union_left _ hH, h⟩
        · let e' : R := ⟨e, he, h⟩
          refine Set.mem_iUnion₂.mpr ⟨B e', Finset.mem_union_right _ <| Finset.mem_image_of_mem _ (Finset.mem_univ e'), ?_⟩
          rw [hB]
          exact rfl
  · calc
      (D ∪ F).card ≤ D.card + F.card := Finset.card_union_le _ _
      _ ≤ D.card + (Finset.univ : Finset R).card := Nat.add_le_add_left Finset.card_image_le D.card
      _ = _ := by simp [R, Set.ncard_eq_toFinset_card']

end Erdos184Prep
