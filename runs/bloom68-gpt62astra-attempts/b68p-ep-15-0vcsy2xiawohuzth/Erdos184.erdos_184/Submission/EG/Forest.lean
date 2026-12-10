import FormalConjecturesUtil

/-! # Reducing a cycle-and-edge bound to a cycle bound for even graphs

A maximal even spanning subgraph leaves a forest: any cycle in its complement
could be added without changing the parity of any degree. Apply the cycle bound
to that even graph and use one singleton piece per remaining edge.
-/

namespace Research184
open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

namespace Forest

private theorem even_cycle_degree {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsCycle) (v : V) [Fintype (p.toSubgraph.spanningCoe.neighborSet v)] :
    Even (p.toSubgraph.spanningCoe.degree v) := by
  rw [Subgraph.degree_spanningCoe]
  by_cases h : v ∈ p.toSubgraph.verts
  · rw [Subgraph.degree, Set.fintypeCard_eq_ncard,
        hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp h)]
    decide
  · rw [Subgraph.degree_of_notMem_verts h]
    decide

omit [Fintype V] in
private theorem even_degree_sup {E C : SimpleGraph V} (h : Disjoint E C) {v : V}
    [Fintype (E.neighborSet v)] [Fintype (C.neighborSet v)] [Fintype ((E ⊔ C).neighborSet v)]
    (he : Even (E.degree v)) (hc : Even (C.degree v)) : Even ((E ⊔ C).degree v) := by
  rw [degree, neighborFinset_sup_of_disjoint v h, Finset.card_disjUnion]
  exact he.add hc

/-- An acyclic finite graph has at most `n - 1` edges (also valid for `n = 0`),
since for nonempty `V` it can be extended to a tree in the complete graph. -/
theorem card_edges_of_acyclic {F : SimpleGraph V} [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V - 1 := by
  rcases isEmpty_or_nonempty V with h | h
  · simpa using F.card_edgeFinset_le_card_choose_two
  · obtain ⟨T, hFT, _, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic
        (show F ≤ completeGraph V from le_top) hF
    have hle := Finset.card_le_card (edgeFinset_mono hFT)
    have hcard := hT.card_edgeFinset
    omega

end Forest

open Forest in
/-- Peel off a forest of at most `n - 1` edges to obtain an even spanning subgraph. -/
theorem exists_even_spanning_forest (G : SimpleGraph V) :
    ∃ E ≤ G, (∀ v, Even (E.degree v)) ∧ (G \ E).IsAcyclic ∧
      (G \ E).edgeFinset.card ≤ Fintype.card V - 1 := by
  let S : Set (SimpleGraph V) := {E | E ≤ G ∧ ∀ v, Even (E.degree v)}
  have hbot : (⊥ : SimpleGraph V) ∈ S := ⟨bot_le, fun v => by simp [degree]⟩
  obtain ⟨E, hE⟩ := S.toFinite.exists_maximal ⟨⊥, hbot⟩
  obtain ⟨hle, heven⟩ : E ≤ G ∧ ∀ v, Even (E.degree v) := hE.prop
  suffices forest : (G \ E).IsAcyclic from ⟨E, hle, heven, forest, card_edges_of_acyclic forest⟩
  intro v p hp
  let C := p.toSubgraph.spanningCoe
  have hC : C ≤ G \ E := p.toSubgraph.spanningCoe_le
  have hdis : Disjoint E C := disjoint_sdiff_self_right.mono_right hC
  have hadd : E ⊔ C ∈ S := ⟨sup_le hle (hC.trans sdiff_le),
    fun w => by
      simpa only [← card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard] using
        even_degree_sup hdis (heven w) (even_cycle_degree hp w)⟩
  have hempty : C = ⊥ := hdis.symm.eq_bot_of_le (le_sup_right.trans (hE.le_of_ge hadd le_sup_left))
  have hadj : C.Adj v p.snd := p.toSubgraph_adj_snd hp.not_nil
  rw [hempty] at hadj
  exact hadj

namespace Forest

/-- Regard a piece of a spanning subgraph as a piece of the original graph,
without changing either its vertex set or its adjacency relation. -/
private def promote {E G : SimpleGraph V} (hle : E ≤ G) (H : E.Subgraph) : G.Subgraph where
  verts := H.verts
  Adj := H.Adj
  adj_sub h := hle (H.adj_sub h)
  edge_vert := H.edge_vert
  symm := H.symm

private theorem card_coe_edges {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective (Subtype.val_injective (p := (· ∈ H.verts))))]

end Forest

open Forest in
/-- Within a class closed under taking spanning subgraphs, a bound of `k` cycles
for even graphs yields a bound of `k + n` cycles and single edges for all graphs. -/
theorem partition_of_even_spanning_bound (P : SimpleGraph V → Prop)
    (hclosed : ∀ ⦃E G : SimpleGraph V⦄, E ≤ G → P G → P E) (k : ℕ)
    (hbound : ∀ E : SimpleGraph V, P E → (∀ v, Even (E.degree v)) →
      ∃ D : Finset E.Subgraph, (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
        IsDecomposition E D ∧ D.card ≤ k)
    (G : SimpleGraph V) (hG : P G) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨
      H.coe.edgeFinset.card = 1) ∧ IsDecomposition G D ∧ D.card ≤ k + Fintype.card V := by
  obtain ⟨E, hle, heven, _, hcard⟩ := exists_even_spanning_forest G
  obtain ⟨D, hcycle, hdec, hk⟩ := hbound E (hclosed hle hG) heven
  let F := G \ E
  have pieces : ∀ x ∈ G.edgeSet, ∃ H : G.Subgraph, H.edgeSet = {x} :=
    Sym2.ind fun a b (hab : G.Adj a b) => ⟨G.subgraphOfAdj hab, edgeSet_subgraphOfAdj hab⟩
  choose R hR using (fun e : F.edgeSet => pieces e (edgeSet_mono (sdiff_le : F ≤ G) e.property))
  let A := D.image (promote hle)
  let B := Finset.univ.image R
  refine ⟨A ∪ B, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    rcases Finset.mem_union.mp hH with h | h
    · obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hconn, hreg⟩ := hcycle L hL
      refine Or.inl ⟨hconn, fun v => ?_⟩
      have old := hreg (⟨v.val, v.property⟩ : L.verts)
      rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard] at old ⊢
      exact old
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (by rw [card_coe_edges, hR e, Set.ncard_singleton])
  · rw [Finset.coe_union]
    apply Set.PairwiseDisjoint.union
    · intro H hH K hK hne
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hK
      exact hdec.1 hL hM (fun h => hne (congrArg (promote hle) h))
    · intro H hH K hK hne
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
      change Disjoint (R e).edgeSet (R f).edgeSet
      rw [hR, hR]
      exact Set.disjoint_singleton.mpr fun h => hne (congrArg R (Subtype.ext h))
    · intro H hH K hK _
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
      rw [hR, Set.disjoint_singleton_right]
      have hf : e.val ∈ G.edgeSet \ E.edgeSet := by simpa only [F, edgeSet_sdiff] using e.property
      exact fun he => hf.2 (L.edgeSet_subset he)
  · ext x
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨H, _, he⟩ => H.edgeSet_subset he, fun hx => ?_⟩
    by_cases he : x ∈ E.edgeSet
    · rw [← hdec.2, Set.mem_iUnion₂] at he
      obtain ⟨H, hH, hxH⟩ := he
      exact ⟨promote hle H, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hH), hxH⟩
    · let e : F.edgeSet := ⟨x, by change x ∈ (G \ E).edgeSet; rw [edgeSet_sdiff]; exact ⟨hx, he⟩⟩
      exact ⟨R e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e)),
        by rw [hR e]; rfl⟩
  · have hB : B.card ≤ F.edgeFinset.card := Finset.card_image_le.trans_eq (by
      rw [Finset.card_univ, card_edgeSet])
    exact (Finset.card_union_le A B).trans (Nat.add_le_add (Finset.card_image_le.trans hk)
      (hB.trans (hcard.trans (Nat.sub_le ..))))

end Research184
