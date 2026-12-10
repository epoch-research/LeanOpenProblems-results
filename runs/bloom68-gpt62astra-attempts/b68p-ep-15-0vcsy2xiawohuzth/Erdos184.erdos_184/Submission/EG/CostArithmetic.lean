import Submission.EG.Interface

/-! Arithmetic for edge-disjoint cycle and singleton-edge decompositions. -/

namespace Research184
open SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Increasing the budget does not change the witness. -/
theorem good_mono {G : SimpleGraph V} {k l : ℕ} (h : Good G k) (hkl : k ≤ l) : Good G l := by
  obtain ⟨D, hp, hd, hk⟩ := h
  exact ⟨D, hp, hd, hk.trans hkl⟩

private abbrev Piece (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] : Prop :=
  (G.Connected ∧ G.IsRegularOfDegree 2) ∨ G.edgeFinset.card = 1

omit [Fintype V] [Fintype W] in
private theorem piece_iso {E : SimpleGraph V} {F : SimpleGraph W} [E.LocallyFinite] [F.LocallyFinite]
    [Fintype E.edgeSet] [Fintype F.edgeSet] (e : E ≃g F) :
    Piece E → Piece F := by
  rintro (⟨hc, hd⟩ | he)
  · refine Or.inl ⟨e.connected_iff.mp hc, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (e.degree_eq x).trans (hd x)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans he)

/-- Map a partition into an ambient graph, covering precisely the image of its edges. -/
private theorem copy_pieces {E : SimpleGraph V} {F : SimpleGraph W} {k : ℕ}
    (f : Copy E F) (h : Good E k) : ∃ D : Finset F.Subgraph,
    (∀ H ∈ D, Piece H.coe) ∧
    Set.PairwiseDisjoint (D : Set F.Subgraph) Subgraph.edgeSet ∧
    (⋃ H ∈ D, H.edgeSet) = Sym2.map f.toHom '' E.edgeSet ∧ D.card ≤ k := by
  obtain ⟨D, hp, hd, hk⟩ := h
  refine ⟨D.image (Subgraph.map f.toHom), ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro L hL
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hL
    exact piece_iso (f.isoSubgraphMap H) (hp H hH)
  · intro L hL M hM hne
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hM
    change Disjoint (H.map f.toHom).edgeSet (K.map f.toHom).edgeSet
    simp only [Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective f.injective)
      (hd.1 hH hK fun heq => hne (congrArg (Subgraph.map f.toHom) heq))
  · rw [Finset.set_biUnion_finset_image, ← hd.2]
    simp only [Subgraph.edgeSet_map, Set.image_iUnion]

/-- Injectively relabel vertices, allowing arbitrary extra isolated vertices. -/
theorem good_map {E : SimpleGraph V} {k : ℕ} (f : V ↪ W) (h : Good E k) : Good (E.map f) k := by
  obtain ⟨D, hp, hpair, hc, hk⟩ := copy_pieces (Embedding.map f E).toCopy h
  exact ⟨D, hp, ⟨hpair, hc.trans (edgeSet_map f E).symm⟩, hk⟩

/-- Partitions of two edge-disjoint spanning graphs add. -/
theorem good_merge {E F : SimpleGraph V} {k l : ℕ} (hd : Disjoint E F)
    (hE : Good E k) (hF : Good F l) : Good (E ⊔ F) (k + l) := by
  obtain ⟨A, hpA, hdA, hcA, hk⟩ := copy_pieces (Copy.ofLE E (E ⊔ F) le_sup_left) hE
  obtain ⟨B, hpB, hdB, hcB, hl⟩ := copy_pieces (Copy.ofLE F (E ⊔ F) le_sup_right) hF
  simp only [Copy.coe_toHom, Copy.coe_ofLE, Sym2.map_id, Set.image_id] at hcA hcB
  refine ⟨A ∪ B, ?_, ⟨?_, ?_⟩, (Finset.card_union_le A B).trans (Nat.add_le_add hk hl)⟩
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (hpA H) (hpB H)
  · rw [Finset.coe_union]
    apply hdA.union hdB
    intro H hH K hK _
    apply (disjoint_edgeSet.mpr hd).mono
    · rw [← hcA]
      exact Set.subset_biUnion_of_mem hH
    · rw [← hcB]
      exact Set.subset_biUnion_of_mem hK
  · rw [Finset.set_biUnion_union, hcA, hcB, edgeSet_sup]

private theorem card_coe_edges {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective (Subtype.val_injective (p := (· ∈ H.verts))))]

/-- Pay one singleton piece per edge. -/
theorem good_edges (G : SimpleGraph V) : Good G G.edgeFinset.card := by
  have pieces : ∀ x ∈ G.edgeSet, ∃ H : G.Subgraph, H.edgeSet = {x} :=
    Sym2.ind fun a b (hab : G.Adj a b) => ⟨G.subgraphOfAdj hab, edgeSet_subgraphOfAdj hab⟩
  choose R hR using (fun e : G.edgeSet => pieces e e.2)
  refine ⟨Finset.univ.image R, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans_eq ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact Or.inr (by rw [card_coe_edges, hR, Set.ncard_singleton])
  · intro H hH K hK hne
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
    change Disjoint (R e).edgeSet (R f).edgeSet
    rw [hR, hR]
    exact Set.disjoint_singleton.mpr fun h => hne (congrArg R (Subtype.ext h))
  · ext x
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨H, _, hx⟩ => H.edgeSet_subset hx, fun hx => ?_⟩
    let e : G.edgeSet := ⟨x, hx⟩
    exact ⟨R e, Finset.mem_image_of_mem _ (Finset.mem_univ e), by rw [hR]; rfl⟩
  · rw [Finset.card_univ, card_edgeSet]

private theorem good_of_piece {G : SimpleGraph V} (h : Piece G) : Good G 1 := by
  refine ⟨{⊤}, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain rfl := Finset.mem_singleton.mp hH
    exact piece_iso Subgraph.topIso.symm h
  · simp
  · simp
  · simp

/-- A simple cycle costs one, independently of the isolated vertices outside it. -/
theorem good_cycle {G : SimpleGraph V} {v : V} {p : G.Walk v v} (hp : p.IsCycle) :
    Good p.toSubgraph.spanningCoe 1 := by
  rw [← p.toSubgraph.spanningCoe_coe]
  apply good_map (Function.Embedding.subtype _)
  apply good_of_piece
  refine Or.inl ⟨p.toSubgraph_connected.coe, fun w => ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.2)

/-- Sum the budgets of a finite edge-disjoint family, including the empty family. -/
theorem good_iSup {ι : Type*} [Fintype ι] (E : ι → SimpleGraph V) (c : ι → ℕ)
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) (hE : ∀ i, Good (E i) (c i)) :
    Good (⨆ i, E i) (∑ i, c i) := by
  have aux (s : Finset ι) : Good (s.sup E) (∑ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simpa [edgeFinset_card, Set.fintypeCard_eq_ncard] using (good_edges (⊥ : SimpleGraph V))
    | insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sum_insert hi]
      exact good_merge (Finset.disjoint_sup_right.mpr fun _ hj => hd (ne_of_mem_of_not_mem hj hi).symm)
        (hE i) ih
  simpa only [Finset.sup_univ_eq_iSup] using aux Finset.univ

end Research184
