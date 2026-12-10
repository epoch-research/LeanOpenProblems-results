import Submission.E184.Cost

/-! # Edge-finset partitions and subgraph decompositions

A list cycle is realized by walking through the list and returning to its first vertex.
All comparisons between subgraphs use their edge sets in the *ambient* vertex type.
-/

namespace Erdos184.EG

open SimpleGraph
open scoped Classical

/-- Predicate verified when an edge-set piece is realized as a subgraph. -/
def PieceGraph {T : Type*} [Fintype T] (H : SimpleGraph T) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private lemma pathEdges_support {u v : V} (p : G.Walk u v) :
    pathEdges p.support = p.edges.toFinset := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.support_cons, Walk.edges_cons, List.toFinset_cons, ← ih]
    rw [← q.cons_tail_support]
    rfl

variable [Fintype V]

private lemma isChain_of_pathEdges_subset :
    ∀ (l : List V), pathEdges l ⊆ G.edgeFinset → l.IsChain G.Adj
  | [], _ => .nil
  | [x], _ => .singleton x
  | _ :: y :: ys, hs => .cons_cons (mem_edgeFinset.mp (hs (Finset.mem_insert_self ..)))
      (isChain_of_pathEdges_subset (y :: ys) ((Finset.subset_insert ..).trans hs))

private lemma exists_cycle_of_list (l : List V) (hn : l.Nodup) (hl : 3 ≤ l.length)
    (hs : cycleEdges l ⊆ G.edgeFinset) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.edges.toFinset = cycleEdges l := by
  cases l with
  | nil => simp at hl
  | cons x xs =>
    let t := (x :: xs) ++ [x]
    have hc : t.IsChain G.Adj := isChain_of_pathEdges_subset t hs
    let q := Walk.ofSupport t (by simp [t]) hc
    let p : G.Walk x x := q.copy (by simp [t]) (by simp [t])
    have hsup : p.support = t :=
      (q.support_copy (u' := x) (v' := x) (by simp [t]) (by simp [t])).trans
        (Walk.support_ofSupport _ hc)
    have hlen : p.length = (x :: xs).length := by
      have h := p.length_support
      rw [hsup] at h
      simpa [t] using h.symm
    refine ⟨x, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen ▸ hl⟩, ?_⟩
    · apply Walk.IsPath.mk'
      rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hsup]
      exact List.nodup_append_comm.mpr hn
    · rw [← pathEdges_support, hsup]
      rfl

omit [DecidableEq V] in
private lemma coe_card_edgeFinset (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.toFinset.card := by
  rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card',
    ← H.image_coe_edgeSet_coe]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm

omit [DecidableEq V] in
private lemma isCycleOrEdge_of_cycle {v : V} (p : G.Walk v v) (hp : p.IsCycle) :
    PieceGraph p.toSubgraph.coe := by
  refine Or.inl ⟨p.toSubgraph_connected, fun w ↦ ?_⟩
  rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
  exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp w.property)

/-- Realize a single edge-finset piece as a subgraph, with exactly its specified edges. -/
theorem IsPiece.exists_subgraph {s : ESet V} (h : IsPiece s) (hs : s ⊆ G.edgeFinset) :
    ∃ H : G.Subgraph, PieceGraph H.coe ∧ H.edgeSet = (s : Set (Sym2 V)) := by
  rcases h with ⟨x, y, _, rfl⟩ | ⟨l, hn, hl, rfl⟩
  · have ha : G.Adj x y := mem_edgeFinset.mp (hs (Finset.mem_singleton_self _))
    refine ⟨G.subgraphOfAdj ha, Or.inr ?_, ?_⟩
    · exact (coe_card_edgeFinset (G.subgraphOfAdj ha)).trans (by simp [G.edgeSet_subgraphOfAdj ha])
    · simp [G.edgeSet_subgraphOfAdj ha]
  · obtain ⟨v, p, hp, hE⟩ := exists_cycle_of_list l hn hl hs
    refine ⟨p.toSubgraph, isCycleOrEdge_of_cycle p hp, ?_⟩
    rw [← hE]
    ext e
    simp

/-- A bounded edge-finset partition gives a decomposition in the sense of `Submission.Spec`. -/
theorem Cost.exists_decomposition {k : ℕ} (h : Cost G.edgeFinset k) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, PieceGraph H.coe) ∧ IsDecomposition G D ∧
      D.card ≤ k := by
  obtain ⟨T, hT, hd, hc, hk⟩ := h
  have pieces (s : ESet V) (hs : s ∈ T) :
      ∃ H : G.Subgraph, PieceGraph H.coe ∧ H.edgeSet = (s : Set (Sym2 V)) :=
    (hT s hs).exists_subgraph (hc ▸ Finset.subset_biUnion_of_mem id hs)
  choose! f hf he using pieces
  refine ⟨T.image f, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans hk⟩
  · intro H hH
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hH
    exact hf s hs
  · intro A ha B hb hne
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    change Disjoint (f s).edgeSet (f t).edgeSet
    rw [he s hs, he t ht]
    exact Finset.disjoint_coe.mpr (hd hs ht (fun hst ↦ hne (congrArg f hst)))
  · calc
      (⋃ H ∈ T.image f, H.edgeSet) = ⋃ s ∈ T, (f s).edgeSet := by simp
      _ = ⋃ s ∈ T, (s : Set (Sym2 V)) := by
        exact Set.iUnion_congr fun s ↦ Set.iUnion_congr fun hs ↦ he s hs
      _ = G.edgeSet := by
        simpa only [Finset.coe_biUnion, Finset.mem_coe, id_eq, coe_edgeFinset] using
          congrArg (fun S : ESet V ↦ (S : Set (Sym2 V))) hc

end Erdos184.EG
