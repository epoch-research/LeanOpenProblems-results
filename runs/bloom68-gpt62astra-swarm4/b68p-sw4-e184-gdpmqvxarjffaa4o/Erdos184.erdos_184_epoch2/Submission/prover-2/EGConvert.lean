import Submission.EGBase
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Decomposition
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.List.Nodup

/-! # From finite edge partitions to decompositions of a simple graph -/

open SimpleGraph
open scoped Classical

namespace EG

variable {V : Type*} [DecidableEq V]

/-- The same predicate as `Erdos184.IsCycleOrEdge`, kept independent of the problem file. -/
def CycleOrEdge {U : Type*} [Fintype U] (H : SimpleGraph U) : Prop :=
  (H.Connected ∧ H.IsRegularOfDegree 2) ∨ H.edgeFinset.card = 1

/-- Realize an edge set as a subgraph, using only endpoints of its edges as vertices. -/
def asSubgraph (G : SimpleGraph V) [Fintype G.edgeSet]
    (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) : G.Subgraph where
  verts := ↑(verts P)
  Adj u v := s(u, v) ∈ P
  adj_sub h := mem_edgeFinset.mp (hP h)
  edge_vert {u v} h := Finset.mem_biUnion.mpr
    ⟨s(u, v), h, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap (a := v) (b := u)]⟩

@[simp]
theorem edgeSet_asSubgraph (G : SimpleGraph V) [Fintype G.edgeSet]
    (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) :
    (asSubgraph G P hP).edgeSet = (P : Set (Sym2 V)) := by
  ext e
  induction e using Sym2.ind with | h u v => rfl

private theorem pathEdges_cons_pair (u v : V) (l : List V) :
    pathEdges (u :: v :: l) = insert s(u, v) (pathEdges (v :: l)) := by
  simp [pathEdges]

private theorem pathEdges_eq_zip (l : List V) :
    pathEdges l = (List.zipWith (s(·, ·)) l l.tail).toFinset := by
  match l with
  | [] | [_] => simp [pathEdges]
  | u :: v :: l =>
    rw [pathEdges_cons_pair, pathEdges_eq_zip (v :: l)]
    simp

private theorem chain_of_pathEdges_subset (G : SimpleGraph V) [Fintype G.edgeSet] (l : List V)
    (h : pathEdges l ⊆ G.edgeFinset) : l.IsChain G.Adj := by
  match l with
  | [] => exact .nil
  | [u] => exact .singleton _
  | u :: v :: l =>
    rw [pathEdges_cons_pair, Finset.insert_subset_iff] at h
    exact List.isChain_cons_cons.mpr
      ⟨mem_edgeFinset.mp h.1, chain_of_pathEdges_subset G (v :: l) h.2⟩

/-- Recover a closed mathlib walk from the cyclic vertex ordering of a piece. -/
private theorem walk_of_cycEdges (G : SimpleGraph V) [Fintype G.edgeSet]
    (l : List V) (hn : l.Nodup) (hl : 3 ≤ l.length) (hs : cycEdges l ⊆ G.edgeFinset) :
    ∃ (u : V) (w : G.Walk u u), w.IsCycle ∧ w.edges.toFinset = cycEdges l := by
  cases l with
  | nil => simp at hl
  | cons u t =>
    let c := (u :: t) ++ [u]
    have hc : c ≠ [] := by simp [c]
    have hc' : c.IsChain G.Adj := chain_of_pathEdges_subset G c (by simpa [cycEdges, c] using hs)
    let w : G.Walk u u := (Walk.ofSupport c hc hc').copy (by simp [c]) (by simp [c])
    have hw : w.support = c :=
      (Walk.support_copy (Walk.ofSupport c hc hc') _ _).trans (Walk.support_ofSupport hc hc')
    have hlen : 3 ≤ w.length := by
      have h := w.length_support
      rw [hw] at h
      simp [c] at h hl
      omega
    have hcycle : w.IsCycle := by
      refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩
      rw [w.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hw]
      change (t ++ [u]).Nodup
      exact List.nodup_append_comm.mpr hn
    refine ⟨u, w, hcycle, ?_⟩
    rw [Walk.edges_eq_zipWith_support, hw, ← pathEdges_eq_zip]
    simp [cycEdges, c]

private theorem asSubgraph_of_walk (G : SimpleGraph V) [Fintype G.edgeSet] {u v : V}
    (w : G.Walk u v) (hn : ¬w.Nil) (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset)
    (he : w.edges.toFinset = P) : asSubgraph G P hP = w.toSubgraph := by
  apply Subgraph.ext
  · ext x
    change x ∈ verts P ↔ _
    rw [w.mem_verts_toSubgraph, Walk.mem_support_iff_exists_mem_edges_of_not_nil hn, ← he]
    simp [verts]
  · funext a b
    apply propext
    change s(a, b) ∈ P ↔ s(a, b) ∈ w.toSubgraph.edgeSet
    rw [w.mem_edges_toSubgraph, ← he, List.mem_toFinset]

omit [DecidableEq V] in
private theorem card_edgeFinset_coe_eq_ncard (G : SimpleGraph V) [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]

/-- The edges of the coerced graph are in bijection with the original edges in `P`. -/
theorem card_edgeFinset_asSubgraph (G : SimpleGraph V) [Fintype V]
    (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) :
    (asSubgraph G P hP).coe.edgeFinset.card = P.card := by
  rw [card_edgeFinset_coe_eq_ncard, edgeSet_asSubgraph, Set.ncard_coe_finset]

/-- A good finite edge set gives a cycle or a single edge in the graph-theoretic sense. -/
theorem good_asSubgraph (G : SimpleGraph V) [Fintype V]
    (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) (hg : Good P) :
    CycleOrEdge (asSubgraph G P hP).coe := by
  rcases hg with h | ⟨l, hn, hl, rfl⟩
  · exact Or.inr ((card_edgeFinset_asSubgraph G P hP).trans h)
  · obtain ⟨u, w, hw, he⟩ := walk_of_cycEdges G l hn hl hP
    rw [asSubgraph_of_walk G w hw.not_nil _ hP he]
    refine Or.inl ⟨w.toSubgraph_connected.coe, ?_⟩
    intro v
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)

/-- In the reverse direction, dropping the repeated final vertex from a cycle gives
its ordering in the finite-edge-set representation. -/
theorem good_edges_of_isCycle {G : SimpleGraph V} {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    Good w.edges.toFinset := by
  refine Or.inr ⟨w.dropLast.support, hw.isPath_dropLast.support_nodup, ?_, ?_⟩
  · rw [w.dropLast.length_support, Walk.length_dropLast_add_one hw.not_nil]
    exact hw.three_le_length
  · have ht : w.dropLast.support.take 1 = [u] := by
      exact congrArg (List.take 1) w.dropLast.cons_tail_support.symm
    rw [cycEdges, ht, Walk.support_dropLast_concat hw.not_nil, pathEdges_eq_zip,
      Walk.edges_eq_zipWith_support]

private theorem exists_spanning_cycle {U : Type*} [Fintype U] (H : SimpleGraph U)
    (hc : H.Connected) (hr : H.IsRegularOfDegree 2) :
    ∃ (u : U) (w : H.Walk u u), w.IsCycle ∧ w.toSubgraph = ⊤ := by
  obtain ⟨u⟩ := hc.nonempty
  have hn (v : U) : (H.neighborSet v).ncard = 2 := by
    rw [← Set.fintypeCard_eq_ncard, H.card_neighborSet_eq_degree]
    exact hr v
  have hcy : H.IsCycles := fun {_} _ ↦ hn _
  obtain ⟨w, hw, hs⟩ := hcy.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk u) ConnectedComponent.connectedComponentMk_mem
    (Set.nonempty_of_ncard_ne_zero (by rw [hn]; decide))
  have hall (v : U) : v ∈ w.toSubgraph.verts := hs ▸ ConnectedComponent.sound (hc v u)
  refine ⟨u, w, hw, Subgraph.ext ?_ ?_⟩
  · exact Set.eq_univ_of_forall hall
  · funext v x
    exact propext (hw.adj_toSubgraph_iff_of_isCycles hcy (hall v) x)

/-- Reading off the ambient edges of any cycle-or-edge subgraph yields a `Good` piece. -/
theorem good_edgeSet_of_cycleOrEdge (G : SimpleGraph V) [Fintype V] (H : G.Subgraph)
    (hh : CycleOrEdge H.coe) : Good H.edgeSet.toFinset := by
  rcases hh with ⟨hc, hr⟩ | he
  · obtain ⟨u, w, hw, ht⟩ := exists_spanning_cycle H.coe hc hr
    have hmap : (w.map H.hom).toSubgraph = H := by
      rw [Walk.toSubgraph_map, ht, H.map_hom_top]
    have hset : (w.map H.hom).edges.toFinset = H.edgeSet.toFinset := by
      ext e
      rw [List.mem_toFinset, Set.mem_toFinset, ← Walk.mem_edges_toSubgraph (w.map H.hom), hmap]
    exact hset ▸ good_edges_of_isCycle ((Walk.isCycle_map_iff_of_injective H.hom_injective).mpr hw)
  · apply Or.inl
    rw [← Set.ncard_eq_toFinset_card', ← card_edgeFinset_coe_eq_ncard]
    exact he

theorem good_iff_cycleOrEdge_asSubgraph (G : SimpleGraph V) [Fintype V]
    (P : Finset (Sym2 V)) (hP : P ⊆ G.edgeFinset) :
    Good P ↔ CycleOrEdge (asSubgraph G P hP).coe := by
  refine ⟨good_asSubgraph G P hP, fun h ↦ ?_⟩
  simpa only [edgeSet_asSubgraph, Finset.toFinset_coe] using
    good_edgeSet_of_cycleOrEdge G (asSubgraph G P hP) h

/-- Turn an edge partition into a decomposition by subgraphs without changing the number
of pieces.  The edge set recovers the piece, so distinct pieces give distinct subgraphs. -/
theorem decomposition_of_partition (G : SimpleGraph V) [Fintype V]
    {D : Finset (Finset (Sym2 V))} (hD : Partition G.edgeFinset D) :
    ∃ parts : Finset G.Subgraph, (∀ H ∈ parts, CycleOrEdge H.coe) ∧
      IsDecomposition G parts ∧ parts.card = D.card := by
  obtain ⟨hg, hd, hu⟩ := hD
  have hs (p : D) : p.val ⊆ G.edgeFinset := by
    rw [← hu]
    exact Finset.subset_biUnion_of_mem id p.property
  let f : D ↪ G.Subgraph :=
    ⟨fun p ↦ asSubgraph G p.val (hs p), fun {p q} h ↦ by
      apply Subtype.ext
      apply Finset.coe_injective
      simpa only [edgeSet_asSubgraph] using congrArg Subgraph.edgeSet h⟩
  have hf (p : D) : (f p).edgeSet = (p.val : Set (Sym2 V)) := edgeSet_asSubgraph G p.val (hs p)
  refine ⟨D.attach.map f, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro H hH
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hH
    exact good_asSubgraph G p.val (hs p) (hg p.val p.property)
  · intro H hH K hK hHK
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hH
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hK
    change Disjoint (f p).edgeSet (f q).edgeSet
    rw [hf, hf]
    apply Finset.disjoint_coe.mpr
    exact hd p.property q.property (fun h ↦ hHK (congrArg f (Subtype.ext h)))
  · apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset (fun H _ ↦ H.edgeSet_subset)
    · intro e he
      have he' : e ∈ D.biUnion id := hu ▸ mem_edgeFinset.mpr he
      obtain ⟨P, hP, hep⟩ := Finset.mem_biUnion.mp he'
      let p : D := ⟨P, hP⟩
      refine Set.mem_iUnion₂.mpr ⟨f p, Finset.mem_map_of_mem f (D.mem_attach p), ?_⟩
      rw [hf]
      exact hep

/-- The custom optimal cost is attained by a decomposition in the original graph language. -/
theorem decomposition_card_cost (G : SimpleGraph V) [Fintype V] :
    ∃ parts : Finset G.Subgraph, (∀ H ∈ parts, CycleOrEdge H.coe) ∧
      IsDecomposition G parts ∧ parts.card = cost G.edgeFinset := by
  obtain ⟨D, hD, hcard⟩ := exists_partition G.edgeFinset
  obtain ⟨parts, hg, hd, hc⟩ := decomposition_of_partition G hD
  exact ⟨parts, hg, hd, hc.trans hcard⟩

end EG
