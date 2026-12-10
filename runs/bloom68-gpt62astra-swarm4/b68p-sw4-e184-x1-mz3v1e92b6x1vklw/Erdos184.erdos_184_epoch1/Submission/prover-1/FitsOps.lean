import Submission.Fits

/-! # Operations on bounded decompositions into cycles and single edges -/

open SimpleGraph
open scoped Classical

namespace EG.Fits

variable {V W : Type*} [Fintype V] [Fintype W]
  {G H : SimpleGraph V} {K : SimpleGraph W} {k k' l : ℕ}

theorem mono (h : Fits G k) (hle : k ≤ k') : Fits G k' := by
  obtain ⟨D, hD, hdec, hk⟩ := h
  exact ⟨D, hD, hdec, hk.trans hle⟩

private abbrev Good (P : G.Subgraph) : Prop :=
  (P.coe.Connected ∧ P.coe.IsRegularOfDegree 2) ∨ P.coe.edgeFinset.card = 1

private theorem good_map (c : Copy G K) (P : G.Subgraph) (h : Good P) :
    Good (P.map c.toHom) := by
  let e := c.isoSubgraphMap P
  rcases h with ⟨hconn, hreg⟩ | hedge
  · refine Or.inl ⟨e.connected_iff.mp hconn, ?_⟩
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    exact (e.degree_eq v).trans (hreg v)
  · exact Or.inr (e.card_edgeFinset_eq.symm.trans hedge)

/-- Carry a partition of the edges into a possibly larger ambient graph. Only the
image of the original edge set is covered, even when the copy is not induced. -/
private theorem copy_family (h : Fits G k) (c : Copy G K) {s : Set (Sym2 W)}
    (hs : Sym2.map c.toHom '' G.edgeSet = s) :
    ∃ D : Finset K.Subgraph, (∀ P ∈ D, Good P) ∧
      (D : Set K.Subgraph).PairwiseDisjoint (fun P ↦ P.edgeSet) ∧
      (⋃ P ∈ (D : Set K.Subgraph), P.edgeSet) = s ∧ D.card ≤ k := by
  obtain ⟨D, hgood, ⟨hdisj, hcov⟩, hk⟩ := h
  refine ⟨D.image (Subgraph.map c.toHom), ?_, ?_, ?_, Finset.card_image_le.trans hk⟩
  · intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact good_map c P (hgood P hP)
  · rw [Finset.coe_image]
    rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩ hne
    change Disjoint (P.map c.toHom).edgeSet (Q.map c.toHom).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (Sym2.map.injective c.injective)
      (hdisj hP hQ (ne_of_apply_ne _ hne))
  · rw [Finset.coe_image, Set.biUnion_image]
    simp_rw [Subgraph.edgeSet_map]
    rw [← Set.image_iUnion₂]
    simpa only [Finset.mem_coe, hcov] using hs

theorem map (h : Fits G k) (f : V ↪ W) : Fits (G.map f) k := by
  obtain ⟨D, hgood, hdisj, hcov, hk⟩ := copy_family h (Embedding.map f G).toCopy
    (SimpleGraph.edgeSet_map f G).symm
  exact ⟨D, hgood, ⟨hdisj, hcov⟩, hk⟩

theorem sup (hG : Fits G k) (hH : Fits H l) (hd : Disjoint G H) : Fits (G ⊔ H) (k + l) := by
  obtain ⟨D, dgood, dd, dcov, dk⟩ := copy_family hG (Copy.ofLE G (G ⊔ H) le_sup_left)
    (s := G.edgeSet) (by change Sym2.map id '' _ = _; simp)
  obtain ⟨E, egood, ed, ecov, el⟩ := copy_family hH (Copy.ofLE H (G ⊔ H) le_sup_right)
    (s := H.edgeSet) (by change Sym2.map id '' _ = _; simp)
  refine ⟨D ∪ E, ?_, ⟨?_, ?_⟩, (Finset.card_union_le _ _).trans (Nat.add_le_add dk el)⟩
  · intro P hP
    exact (Finset.mem_union.mp hP).elim (dgood P) (egood P)
  · rw [Finset.coe_union]
    refine dd.union ed fun {P} hP {Q} hQ _ ↦ (disjoint_edgeSet.mpr hd).mono ?_ ?_
    · rw [← dcov]
      exact fun _ he ↦ Set.mem_biUnion hP he
    · rw [← ecov]
      exact fun _ he ↦ Set.mem_biUnion hQ he
  · change (⋃ P ∈ (↑(D ∪ E) : Set (G ⊔ H).Subgraph), P.edgeSet) = _
    rw [Finset.coe_union, Set.biUnion_union, dcov, ecov, edgeSet_sup]

/-- Counting a piece's edges does not depend on whether its vertex type
is its set of vertices or the whole ambient vertex type. -/
private theorem card_coe_edges (P : G.Subgraph) : P.coe.edgeFinset.card = P.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← P.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

theorem singles (G : SimpleGraph V) : Fits G G.edgeFinset.card := by
  have one (e : G.edgeSet) : ∃ P : G.Subgraph, P.edgeSet = {e.val} := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h u v => exact ⟨G.subgraphOfAdj he, edgeSet_subgraphOfAdj he⟩
  choose F hF using one
  refine ⟨Finset.univ.image F, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans G.edgeSet_univ_card.le⟩
  · intro P hP
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hP
    exact Or.inr (by rw [card_coe_edges, hF, Set.ncard_singleton])
  · rw [Finset.coe_image]
    rintro _ ⟨e, _, rfl⟩ _ ⟨e', _, rfl⟩ hne
    change Disjoint (F e).edgeSet (F e').edgeSet
    rw [hF, hF, Set.disjoint_singleton]
    exact fun he ↦ hne (congrArg F (Subtype.ext he))
  · change (⋃ P ∈ (↑(Finset.univ.image F) : Set G.Subgraph), P.edgeSet) = G.edgeSet
    rw [Finset.coe_image, Set.biUnion_image]
    simp_rw [hF]
    ext e
    simp

theorem cycle {v : V} (p : G.Walk v v) (hc : p.IsCycle) : Fits p.toSubgraph.spanningCoe 1 := by
  -- Keep exactly the walk's vertices in the piece; the spanning graph may have isolates.
  let P : p.toSubgraph.spanningCoe.Subgraph := { p.toSubgraph with adj_sub := id }
  refine ⟨{P}, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro Q hQ
    obtain rfl := Finset.mem_singleton.mp hQ
    refine Or.inl ⟨p.toSubgraph_connected.coe, ?_⟩
    intro w
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hc.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)
  · simp
  · simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left]
    rfl

end EG.Fits
