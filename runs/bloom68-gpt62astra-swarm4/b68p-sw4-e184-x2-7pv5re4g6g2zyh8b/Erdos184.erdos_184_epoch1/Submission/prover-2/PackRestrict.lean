import Submission.PackDefs

/-! # Restricting cycle-and-edge packings to a set containing the support -/

namespace Erdos184Aux

open SimpleGraph

variable {V : Type*} [Fintype V]

/-- An injective graph homomorphism preserves the type of each allowed piece. -/
theorem GoodPiece.map_copy {W : Type*} [Fintype W] {A : SimpleGraph V} {B : SimpleGraph W}
    {P : A.Subgraph} (h : GoodPiece P) (f : A.Copy B) : GoodPiece (P.map f.toHom) := by
  classical
  let e := f.isoSubgraphMap P
  rcases h with ⟨hc, hr⟩ | he
  · refine Or.inl ⟨e.connected_iff.mp hc, ?_⟩
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    exact (e.degree_eq u).trans (hr u)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Vertices outside the support-containing set `U` need not occur in the decomposition. -/
theorem hasPack_of_induce [DecidableEq V] (G : SimpleGraph V) (U : Finset V)
    (hs : G.support ⊆ (U : Set V)) {k : ℕ}
    (h : HasPack (G.induce (U : Set V)) k) : HasPack G k := by
  classical
  let f := Copy.induce G (U : Set V)
  obtain ⟨D, hgood, ⟨hdis, hcover⟩, hcard⟩ := h
  refine ⟨D.image (Subgraph.map f.toHom), ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hcard⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    exact (hgood Q hQ).map_copy f
  · intro P hP Q hQ hne
    obtain ⟨P', hP', rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨Q', hQ', rfl⟩ := Finset.mem_image.mp hQ
    change Disjoint (P'.map f.toHom).edgeSet (Q'.map f.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective)
      (hdis hP' hQ' (ne_of_apply_ne (Subgraph.map f.toHom) hne))
  · change (⋃ P ∈ (↑(D.image (Subgraph.map f.toHom)) : Set G.Subgraph), P.edgeSet) = G.edgeSet
    rw [Finset.coe_image, Set.biUnion_image]
    simp_rw [Subgraph.edgeSet_map]
    rw [← Set.image_iUnion₂]
    simp only [Finset.mem_coe, hcover]
    exact (edgeSet_map (Function.Embedding.subtype _) _).symm.trans
      (congrArg edgeSet ((G.spanningCoe_induce_eq_self _).mpr hs))

variable [DecidableEq V] (G : SimpleGraph V) (U : Finset V)

open scoped Classical in
/-- Even if `G` has isolated vertices outside `U`, only vertex pairs in `U` can be edges. -/
theorem edgeFinset_card_le_sq_of_support (hs : G.support ⊆ (U : Set V)) :
    G.edgeFinset.card ≤ U.card ^ 2 := by
  calc
    G.edgeFinset.card ≤ U.sym2.card := by
      apply Finset.card_le_card
      rw [← Finset.coe_subset, coe_edgeFinset, Finset.coe_sym2]
      exact edgeSet_subset_sym2_iff.mpr hs
    _ ≤ (U ×ˢ U).card := by rw [Finset.sym2_eq_image]; exact Finset.card_image_le
    _ = U.card ^ 2 := by rw [Finset.card_product, sq]

/-- A bipartite packing estimate on the subtype gives a bound in terms of `U.card`,
not the cardinality of the ambient vertex type. -/
theorem hasPack_bip_on_of_bip (hs : G.support ⊆ (U : Set V)) {k : ℕ} (hb : G.IsBipartite)
    (bb : ∀ B : SimpleGraph U, B.IsBipartite → HasPack B (k * Fintype.card U)) :
    HasPack G (k * U.card) := by
  apply hasPack_of_induce G U hs
  simpa only [Fintype.card_coe] using
    bb (G.induce (U : Set V)) (Colorable.of_hom (Embedding.induce (U : Set V)).toHom hb)

end Erdos184Aux
