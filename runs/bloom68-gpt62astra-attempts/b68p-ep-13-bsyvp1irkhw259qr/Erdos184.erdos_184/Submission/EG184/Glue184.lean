import Submission.EG184.CyclePack184

/-! # Gluing edge partitions for the cycle-or-edge cost

Parts are subgraphs, not necessarily induced or spanning. Local decompositions live
on each part's own vertex type. Only edges must be covered, not isolated vertices.
-/

open SimpleGraph
open scoped Classical

namespace EG184Work

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- Refine each part of an edge decomposition by an exact local decomposition.
`coeSubgraph` lifts the local pieces back to the common ambient vertex type. -/
theorem exact_refine {D : Finset G.Subgraph} (hD : IsDecomposition G D)
    (B : (H : G.Subgraph) → Finset H.coe.Subgraph) (hB : ∀ H ∈ D, Exact H.coe (B H)) :
    Exact G (D.biUnion fun H ↦ (B H).image Subgraph.coeSubgraph) := by
  let T (H : G.Subgraph) := (B H).image Subgraph.coeSubgraph
  have inner (H : G.Subgraph) (hH : H ∈ D) :
      (↑(T H) : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet ∧
      (⋃ K ∈ T H, K.edgeSet) = H.edgeSet := by
    obtain ⟨hp, hc⟩ := map_decomposition H.coeCopy (hB H hH).2
    exact ⟨hp, hc.trans H.image_coe_edgeSet_coe⟩
  change Exact G (D.biUnion T)
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨H, hH, hK⟩ := Finset.mem_biUnion.mp hK
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
    exact (isPiece_map_iff H.coeCopy L).mpr ((hB H hH).1 L hL)
  · rw [Finset.coe_biUnion]
    apply Set.PairwiseDisjoint.biUnion _ (fun H hH ↦ (inner H hH).1)
    intro H hH J hJ hne
    change Disjoint (⋃ K ∈ T H, K.edgeSet) (⋃ K ∈ T J, K.edgeSet)
    rw [(inner H hH).2, (inner J hJ).2]
    exact hD.1 hH hJ hne
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun K _ ↦ K.edgeSet_subset)
    intro e he
    rw [← hD.2] at he
    obtain ⟨H, hH, he⟩ := Set.mem_iUnion₂.mp he
    rw [← (inner H hH).2] at he
    obtain ⟨K, hK, he⟩ := Set.mem_iUnion₂.mp he
    exact Set.mem_iUnion₂.mpr ⟨K, Finset.mem_biUnion.mpr ⟨H, hH, hK⟩, he⟩

/-- Subadditivity over an edge decomposition. Each summand is a cost on a
potentially different vertex type. -/
theorem cost_le_sum_cost_of_decomposition {D : Finset G.Subgraph} (hD : IsDecomposition G D) :
    cost G ≤ ∑ H ∈ D, cost H.coe := by
  choose B hB hcard using fun H : G.Subgraph ↦ exists_exact_cost H.coe
  calc
    cost G ≤ (D.biUnion fun H ↦ (B H).image Subgraph.coeSubgraph).card :=
      cost_le_card (exact_refine hD B fun H _ ↦ hB H)
    _ ≤ ∑ H ∈ D, ((B H).image Subgraph.coeSubgraph).card := Finset.card_biUnion_le
    _ ≤ ∑ H ∈ D, cost H.coe := Finset.sum_le_sum fun H _ ↦ Finset.card_image_le.trans_eq (hcard H)

variable {ι : Type*} [Fintype ι]

/-- Indexed form for a decomposition specified by its image. Repetitions of a
nonempty part need not be edge-disjoint from themselves: refine it only once. -/
theorem cost_le_sum_cost_of_image (P : ι → G.Subgraph)
    (hP : IsDecomposition G (Finset.univ.image P)) : cost G ≤ ∑ i, cost (P i).coe :=
  (cost_le_sum_cost_of_decomposition hP).trans
    (Finset.sum_image_le_of_nonneg fun _ _ ↦ Nat.zero_le _)

omit [Fintype V] in
private theorem pairwiseDisjoint_image (P : ι → G.Subgraph)
    (hd : ∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet) :
    (↑(Finset.univ.image P) : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet := by
  intro H hH K hK hne
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK
  exact hd i j (ne_of_apply_ne P hne)

omit [Fintype V] in
private theorem edgeUnion_image (P : ι → G.Subgraph) :
    (⋃ H ∈ Finset.univ.image P, H.edgeSet) = ⋃ i, (P i).edgeSet := by
  change (⋃ H ∈ (↑(Finset.univ.image P) : Set G.Subgraph), H.edgeSet) = _
  rw [Finset.coe_image, Set.biUnion_image, Finset.coe_univ, Set.biUnion_univ]

/-- Direct indexed partition bound, in particular for `P : Fin k → G.Subgraph`.
This includes `k = 0` and permits empty-edge parts. -/
theorem cost_le_sum_cost_of_partition (P : ι → G.Subgraph)
    (hd : ∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet)
    (hu : (⋃ i, (P i).edgeSet) = G.edgeSet) : cost G ≤ ∑ i, cost (P i).coe :=
  cost_le_sum_cost_of_image P ⟨pairwiseDisjoint_image P hd, (edgeUnion_image P).trans hu⟩

section Packing

/-- A finite packing of cycles or one-edge pieces; coverage is not required. -/
structure IsPacking (A : Finset G.Subgraph) : Prop where
  good : ∀ H ∈ A, IsPiece H
  disjoint : (A : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet

variable {A : Finset G.Subgraph} {R : SimpleGraph V}

/-- Glue *any* exact witness for the residual to the already packed pieces. -/
theorem exact_union_of_packing (hA : IsPacking A) (hRG : R ≤ G)
    (hR : R.edgeSet = G.edgeSet \ ⋃ H ∈ A, H.edgeSet)
    {D : Finset R.Subgraph} (hD : Exact R D) :
    Exact G (A ∪ D.image (Subgraph.map (Hom.ofLE hRG))) := by
  let T := D.image (Subgraph.map (Hom.ofLE hRG))
  obtain ⟨hpw, hcov⟩ := map_decomposition (Copy.ofLE R G hRG) hD.2
  have hu : (⋃ K ∈ T, K.edgeSet) = G.edgeSet \ ⋃ H ∈ A, H.edgeSet := by
    change (⋃ K ∈ T, K.edgeSet) = Sym2.map id '' R.edgeSet at hcov
    simpa only [← hR, Sym2.map_id, Set.image_id] using hcov
  change Exact G (A ∪ T)
  refine ⟨?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hA.good K hK
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hK
      exact (isPiece_map_ofLE hRG L).mpr (hD.1 L hL)
  · rw [Finset.coe_union]
    apply hA.disjoint.union hpw
    intro H hH K hK _
    apply Set.disjoint_left.mpr
    intro e heH heK
    have he : e ∈ ⋃ L ∈ T, L.edgeSet := Set.mem_iUnion₂.mpr ⟨K, hK, heK⟩
    rw [hu] at he
    exact he.2 (Set.mem_iUnion₂.mpr ⟨H, hH, heH⟩)
  · change (⋃ K ∈ (↑(A ∪ T) : Set G.Subgraph), K.edgeSet) = G.edgeSet
    rw [Finset.coe_union, Set.biUnion_union]
    simp only [Finset.mem_coe, hu]
    exact Set.union_sdiff_cancel (Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset)

/-- Pay once per packed piece, plus the cost of the *exact* remaining edges.
No condition is imposed on isolated vertices. -/
theorem cost_le_card_add_cost_of_packing (hA : IsPacking A) (hRG : R ≤ G)
    (hR : R.edgeSet = G.edgeSet \ ⋃ H ∈ A, H.edgeSet) : cost G ≤ A.card + cost R := by
  obtain ⟨D, hD, hc⟩ := exists_exact_cost R
  calc
    cost G ≤ (A ∪ D.image (Subgraph.map (Hom.ofLE hRG))).card :=
      cost_le_card (exact_union_of_packing hA hRG hR hD)
    _ ≤ A.card + (D.image (Subgraph.map (Hom.ofLE hRG))).card := Finset.card_union_le ..
    _ ≤ A.card + cost R := Nat.add_le_add_left (Finset.card_image_le.trans_eq hc) _

/-- Concrete remainder, with all original vertex labels retained. -/
theorem cost_le_card_add_cost_deleteEdges (hA : IsPacking A) :
    cost G ≤ A.card + cost (G.deleteEdges (⋃ H ∈ A, H.edgeSet)) :=
  cost_le_card_add_cost_of_packing hA (deleteEdges_le _) (edgeSet_deleteEdges ..)

/-- `Fin k` packing version with an explicit budget. -/
theorem cost_le_add_cost_of_fin_packing {k : ℕ} (P : Fin k → G.Subgraph)
    (hg : ∀ i, IsPiece (P i)) (hd : ∀ i j, i ≠ j → Disjoint (P i).edgeSet (P j).edgeSet)
    (hRG : R ≤ G) (hR : R.edgeSet = G.edgeSet \ ⋃ i, (P i).edgeSet) :
    cost G ≤ k + cost R := by
  have hA : IsPacking (Finset.univ.image P) := by
    refine ⟨?_, pairwiseDisjoint_image P hd⟩
    intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    exact hg i
  have hcard : (Finset.univ.image P).card ≤ k := by simpa using (Finset.card_image_le (f := P)
    (s := Finset.univ))
  exact (cost_le_card_add_cost_of_packing hA hRG (by rwa [edgeUnion_image])).trans
    (Nat.add_le_add_right hcard _)

/-- Pay for a packing, then partition the residual on its subgraphs' own vertex types. -/
theorem cost_le_card_add_sum_cost_of_packing (hA : IsPacking A) (hRG : R ≤ G)
    (hR : R.edgeSet = G.edgeSet \ ⋃ H ∈ A, H.edgeSet)
    (Q : ι → R.Subgraph) (hQ : IsDecomposition R (Finset.univ.image Q)) :
    cost G ≤ A.card + ∑ i, cost (Q i).coe :=
  (cost_le_card_add_cost_of_packing hA hRG hR).trans
    (Nat.add_le_add_left (cost_le_sum_cost_of_image Q hQ) _)

/-- Padding a subgraph by isolated vertices does not change its cost. -/
theorem cost_spanningCoe (H : G.Subgraph) : cost H.spanningCoe = cost H.coe :=
  cost_eq_of_embedding H.coeEmbeddingSpanningCoe fun v hv ↦ ⟨⟨v, H.support_subset_verts hv⟩, rfl⟩

/-- The residual can itself be a non-spanning subgraph. Its isolated vertices may be
kept or omitted, and its subpartition lives on its own vertex type. -/
theorem cost_le_card_add_sum_cost_of_packing_subgraph (hA : IsPacking A) (S : G.Subgraph)
    (hS : S.edgeSet = G.edgeSet \ ⋃ H ∈ A, H.edgeSet)
    (Q : ι → S.coe.Subgraph) (hQ : IsDecomposition S.coe (Finset.univ.image Q)) :
    cost G ≤ A.card + ∑ i, cost (Q i).coe := by
  have h := cost_le_card_add_cost_of_packing hA S.spanningCoe_le (S.edgeSet_spanningCoe.trans hS)
  rw [cost_spanningCoe] at h
  exact h.trans (Nat.add_le_add_left (cost_le_sum_cost_of_image Q hQ) _)

/-- A packing on ambient labels pays for the graph consisting of precisely its edges,
even when the pieces were originally typed as subgraphs of a different graph. -/
theorem IsPacking.cost_le_card_of_edgeUnion (hA : IsPacking A)
    (hu : (⋃ H ∈ A, H.edgeSet) = R.edgeSet) : cost R ≤ A.card := by
  have sub (H : A) : H.val.edgeSet ⊆ R.edgeSet := by
    rw [← hu]
    exact fun _ he ↦ Set.mem_iUnion₂.mpr ⟨H.val, H.prop, he⟩
  let Q (H : A) : R.Subgraph := {
    verts := H.val.verts, Adj := H.val.Adj
    adj_sub := fun {v w} h ↦ sub H (show s(v, w) ∈ H.val.edgeSet from h)
    edge_vert := H.val.edge_vert, symm := H.val.symm }
  have hD : Exact R (Finset.univ.image Q) := by
    refine ⟨?_, pairwiseDisjoint_image Q ?_, (edgeUnion_image Q).trans ?_⟩
    · intro K hK
      obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hK
      exact hA.good H.val H.prop
    · intro H K hne
      exact hA.disjoint H.prop K.prop (fun e ↦ hne (Subtype.ext e))
    · change (⋃ H : A, H.val.edgeSet) = R.edgeSet
      exact (Set.iUnion_subtype _ _).trans hu
  exact (cost_le_card hD).trans (Finset.card_image_le.trans_eq (by simp))

end Packing

section VertexPartitions

omit [Fintype ι] in
/-- In a vertex-disjoint edge partition, a good piece meeting a part *in an edge*
has all its edges there. A one-edge piece need not have all its vertices there. -/
private theorem piece_edges_in_part (P : ι → G.Subgraph)
    (full : ∀ i v, v ∈ (P i).verts → ∀ w, G.Adj v w → (P i).Adj v w)
    {H : G.Subgraph} (hH : IsPiece H) (i : ι) (hmeet : (H.edgeSet ∩ (P i).edgeSet).Nonempty) :
    H.edgeSet ⊆ (P i).edgeSet := by
  obtain ⟨e, heH, heP⟩ := hmeet
  rcases hH with ⟨hc, _⟩ | h1
  · let v := e.out.1
    have hvH := H.mem_verts_of_mem_edge heH e.out_fst_mem
    have hvP := (P i).mem_verts_of_mem_edge heP e.out_fst_mem
    have hverts (u : H.verts) : u.val ∈ (P i).verts :=
      ((hc ⟨v, hvH⟩ u).map H.hom).mem_subgraphVerts (full i) hvP
    intro e' he'
    induction e' using Sym2.ind with
    | h a b => exact full i a (hverts ⟨a, H.edge_vert he'⟩) b (H.adj_sub he')
  · rw [card_piece_edges, Set.ncard_eq_one] at h1
    obtain ⟨e', hs⟩ := h1
    rw [hs, Set.mem_singleton_iff] at heH
    simpa only [hs, Set.singleton_subset_iff, ← heH] using heP

/-- Additivity when the parts have disjoint vertex sets. They can be disconnected,
and isolated vertices of `G` need not be assigned to any part. -/
theorem cost_eq_sum_cost_of_vertex_partition (P : ι → G.Subgraph)
    (hv : ∀ i j, i ≠ j → Disjoint (P i).verts (P j).verts)
    (hu : (⋃ i, (P i).edgeSet) = G.edgeSet) : cost G = ∑ i, cost (P i).coe := by
  have hd (i j) (hij : i ≠ j) : Disjoint (P i).edgeSet (P j).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e hi hj
    exact (hv i j hij).notMem_of_mem_left ((P i).mem_verts_of_mem_edge hi e.out_fst_mem)
      ((P j).mem_verts_of_mem_edge hj e.out_fst_mem)
  apply le_antisymm (cost_le_sum_cost_of_partition P hd hu)
  have full (i v) (hv' : v ∈ (P i).verts) (w) (hadj : G.Adj v w) : (P i).Adj v w := by
    have he : s(v, w) ∈ G.edgeSet := hadj
    rw [← hu] at he
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp he
    by_cases hij : i = j
    · subst j; exact hj
    · exact False.elim ((hv i j hij).notMem_of_mem_left hv' ((P j).edge_vert hj))
  obtain ⟨D, hD, hc⟩ := exists_exact_cost G
  let A (i : ι) := D.filter fun H ↦ (H.edgeSet ∩ (P i).edgeSet).Nonempty
  have contain {i H} (h : H ∈ A i) : H.edgeSet ⊆ (P i).edgeSet := by
    obtain ⟨hH, hm⟩ := Finset.mem_filter.mp h
    exact piece_edges_in_part P full (hD.1 H hH) i hm
  have hcost (i : ι) : cost (P i).coe ≤ (A i).card := by
    have sub : A i ⊆ D := Finset.filter_subset ..
    have hp : IsPacking (A i) := ⟨fun H hH ↦ hD.1 H (sub hH), hD.2.1.subset sub⟩
    rw [← cost_spanningCoe]
    apply hp.cost_le_card_of_edgeUnion
    rw [Subgraph.edgeSet_spanningCoe]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun H h ↦ contain (i := i) (H := H) h) ?_
    intro e he
    have hm := (P i).edgeSet_subset he
    rw [← hD.2.2] at hm
    obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp hm
    exact Set.mem_iUnion₂.mpr ⟨H, Finset.mem_filter.mpr ⟨hH, e, heH, he⟩, heH⟩
  have hpw : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro H hi hj
    obtain ⟨e, heH, heI⟩ := (Finset.mem_filter.mp hi).2
    exact (hd i j hij).notMem_of_mem_left heI (contain hj heH)
  calc
    ∑ i, cost (P i).coe ≤ ∑ i, (A i).card := Finset.sum_le_sum fun i _ ↦ hcost i
    _ = (Finset.univ.biUnion A).card := (Finset.card_biUnion hpw).symm
    _ ≤ D.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset ..)
    _ = cost G := hc

/-- In particular, the costs of the connected components add exactly. -/
theorem cost_eq_sum_cost_components (G : SimpleGraph V) :
    cost G = ∑ c : G.ConnectedComponent, cost c.toSimpleGraph := by
  simp_rw [← ConnectedComponent.coe_toSubgraph]
  apply cost_eq_sum_cost_of_vertex_partition ConnectedComponent.toSubgraph
  · exact fun _ _ h ↦ pairwise_disjoint_supp_connectedComponent G h
  · apply Set.Subset.antisymm (Set.iUnion_subset fun c ↦ c.toSubgraph.edgeSet_subset)
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : G.Adj a b := he
      exact Set.mem_iUnion.mpr ⟨G.connectedComponentMk a, rfl,
        ConnectedComponent.connectedComponentMk_eq_of_adj hab.symm, hab⟩

end VertexPartitions

end EG184Work
