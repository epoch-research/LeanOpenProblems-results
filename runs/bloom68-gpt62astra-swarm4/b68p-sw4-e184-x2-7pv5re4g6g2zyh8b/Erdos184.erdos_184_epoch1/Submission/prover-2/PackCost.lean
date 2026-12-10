import Submission.PackDefs

/-! # The minimum size of a cycle-and-edge decomposition -/

namespace Erdos184Aux

open SimpleGraph

variable {V : Type*}

private theorem exists_single_edge_piece (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ P : G.Subgraph, P.edgeSet = {e.val} := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h v w => exact ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩

variable [Fintype V]

/-- Count neighbors and edges in the ambient vertex type, so the characterization is
independent of choices of `Fintype` instances when changing the ambient graph. -/
private theorem goodPiece_iff {G : SimpleGraph V} (P : G.Subgraph) :
    GoodPiece P ↔ (P.coe.Connected ∧ ∀ v : P.verts, (P.neighborSet v).ncard = 2) ∨
      P.edgeSet.ncard = 1 := by
  classical
  have hcard : P.coe.edgeSet.ncard = P.edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective P.coe.edgeSet
      (Sym2.map.injective (Subtype.val_injective (p := (· ∈ P.verts)))), P.image_coe_edgeSet_coe]
  simp only [GoodPiece, IsRegularOfDegree, Subgraph.coe_degree, Subgraph.degree,
    edgeFinset_card, Set.fintypeCard_eq_ncard, hcard]

private theorem hasPack_edges (G : SimpleGraph V) [Fintype G.edgeSet] :
    HasPack G G.edgeFinset.card := by
  classical
  choose f hf using exists_single_edge_piece G
  refine ⟨Finset.univ.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans_eq G.edgeSet_univ_card⟩
  · intro P hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    exact (goodPiece_iff _).2 (.inr (by rw [hf, Set.ncard_singleton]))
  · intro P hP Q hQ hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint (f e).edgeSet (f e').edgeSet
    rw [hf, hf, Set.disjoint_singleton]
    exact fun h ↦ hne (congrArg f (Subtype.ext h))
  · ext e
    constructor
    · intro he
      obtain ⟨P, _, hP⟩ := Set.mem_iUnion₂.mp he
      exact P.edgeSet_subset hP
    · intro he
      let i : G.edgeSet := ⟨e, he⟩
      exact Set.mem_iUnion₂_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ i))
        (by rw [hf]; exact Set.mem_singleton e)

private theorem exists_hasPack (G : SimpleGraph V) : ∃ k, HasPack G k := by
  classical
  exact ⟨_, hasPack_edges G⟩

open scoped Classical in
/-- The least budget for a decomposition of `G` into cycles and single edges. -/
noncomputable def packNum (G : SimpleGraph V) : ℕ := Nat.find (exists_hasPack G)

open scoped Classical in
theorem packNum_spec (G : SimpleGraph V) : HasPack G (packNum G) :=
  Nat.find_spec (exists_hasPack G)

open scoped Classical in
theorem packNum_le_of_hasPack {G : SimpleGraph V} {k : ℕ} (h : HasPack G k) : packNum G ≤ k :=
  Nat.find_min' (exists_hasPack G) h

/-- The edge bound with any chosen enumeration of the edge set. -/
theorem packNum_le_edgeFinset_card (G : SimpleGraph V) [Fintype G.edgeSet] :
    packNum G ≤ G.edgeFinset.card := packNum_le_of_hasPack (hasPack_edges G)

open scoped Classical in
theorem packNum_le_edges (G : SimpleGraph V) : packNum G ≤ G.edgeFinset.card :=
  packNum_le_edgeFinset_card G

/-- Change only the ambient graph of a piece. Its vertex set and adjacency relation stay the same. -/
private def liftPiece {B G : SimpleGraph V} (h : B ≤ G) (P : B.Subgraph) : G.Subgraph where
  verts := P.verts
  Adj := P.Adj
  adj_sub ha := h (P.adj_sub ha)
  edge_vert := P.edge_vert
  symm := P.symm

private theorem lift_pack_family {B G : SimpleGraph V} {k : ℕ} (h : B ≤ G) (hb : HasPack B k) :
    ∃ D : Finset G.Subgraph, (∀ P ∈ D, GoodPiece P) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) (fun P ↦ P.edgeSet) ∧
      (⋃ P ∈ D, P.edgeSet) = B.edgeSet ∧ D.card ≤ k := by
  classical
  obtain ⟨F, hgood, ⟨hdis, hcov⟩, hcard⟩ := hb
  refine ⟨F.image (liftPiece h), ?_, ?_, ?_, Finset.card_image_le.trans hcard⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact (goodPiece_iff _).2 ((goodPiece_iff Q).1 (hgood Q hQ))
  · intro P hP Q hQ hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    exact hdis hP' hQ' (ne_of_apply_ne (liftPiece h) hne)
  · change (⋃ P ∈ (↑(F.image (liftPiece h)) : Set G.Subgraph), P.edgeSet) = B.edgeSet
    rw [Finset.coe_image, Set.biUnion_image]
    exact hcov

/-- Remove any edge-disjoint family of allowed pieces and pack the remaining graph. -/
theorem packNum_delete_family (G : SimpleGraph V) (D : Finset G.Subgraph)
    (hgood : ∀ P ∈ D, GoodPiece P)
    (hdis : Set.PairwiseDisjoint (D : Set G.Subgraph) (fun H ↦ H.edgeSet)) :
    packNum G ≤ D.card + packNum (G.deleteEdges (⋃ H ∈ D, H.edgeSet)) := by
  classical
  let S := ⋃ P ∈ D, P.edgeSet
  obtain ⟨F, hF, hdisF, hcovF, hcardF⟩ :=
    lift_pack_family (G.deleteEdges_le S) (packNum_spec (G.deleteEdges S))
  apply packNum_le_of_hasPack
  refine ⟨D ∪ F, ?_, ⟨?_, ?_⟩, (Finset.card_union_le D F).trans (Nat.add_le_add_left hcardF _)⟩
  · intro P hP
    exact (Finset.mem_union.mp hP).elim (hgood P) (hF P)
  · rw [Finset.coe_union]
    apply hdis.union hdisF
    intro P hP Q hQ _
    apply Set.disjoint_left.mpr
    intro e heP heQ
    have he : e ∈ (G.deleteEdges S).edgeSet := hcovF ▸ Set.mem_iUnion₂_of_mem hQ heQ
    rw [edgeSet_deleteEdges] at he
    exact he.2 (Set.mem_iUnion₂_of_mem hP heP)
  · change (⋃ P ∈ (↑(D ∪ F) : Set G.Subgraph), P.edgeSet) = G.edgeSet
    rw [Finset.coe_union, Set.biUnion_union]
    change S ∪ (⋃ P ∈ F, P.edgeSet) = G.edgeSet
    rw [hcovF, edgeSet_deleteEdges]
    exact Set.union_sdiff_cancel (Set.iUnion₂_subset fun P _ ↦ P.edgeSet_subset)

/-- Pack a subgraph and its edge complement separately. -/
theorem packNum_sdiff (G B : SimpleGraph V) (h : B ≤ G) :
    packNum G ≤ packNum B + packNum (G \ B) := by
  obtain ⟨D, hg, hd, hcov, hc⟩ := lift_pack_family h (packNum_spec B)
  have hbound := packNum_delete_family G D hg hd
  rw [hcov, deleteEdges_edgeSet] at hbound
  exact hbound.trans (Nat.add_le_add_right hc _)

theorem packNum_delete_cycle {G : SimpleGraph V} {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    packNum G ≤ 1 + packNum (G.deleteEdges {e | e ∈ p.edges}) := by
  have hg : GoodPiece p.toSubgraph := by
    exact (goodPiece_iff _).2 <| .inl ⟨p.toSubgraph_connected, fun x ↦
      hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.property)⟩
  simpa [Walk.edgeSet] using packNum_delete_family G {p.toSubgraph} (by simpa using hg) (by simp)

end Erdos184Aux
