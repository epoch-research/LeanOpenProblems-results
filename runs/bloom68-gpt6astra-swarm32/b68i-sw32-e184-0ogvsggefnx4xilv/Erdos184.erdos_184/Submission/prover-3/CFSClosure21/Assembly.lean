import Submission.CFSClosure21.Greedy
import Submission.Lovasz.Balanced

/-!
# CFS path-closure assembly

Balanced paths in the graph outside a reservoir are closed by the simultaneous
connectors. The unused original edges all meet the reservoir.
-/

set_option maxHeartbeats 1000000

open SimpleGraph
open scoped BigOperators

namespace CFSClosure21

variable {V : Type*}

/-- The spanning graph retaining exactly the edges with both endpoints outside U. -/
def outsideGraph (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ U ∧ y ∉ U
  symm := ⟨by rintro x y ⟨h, hx, hy⟩; exact ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨by intro x h; exact G.loopless.irrefl x h.1⟩

instance outsideGraph_decidableRel [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    DecidableRel (outsideGraph G U).Adj := by
  intro x y
  change Decidable (G.Adj x y ∧ x ∉ U ∧ y ∉ U)
  infer_instance

@[simp]
theorem outsideGraph_adj (G : SimpleGraph V) (U : Finset V) (x y : V) :
    (outsideGraph G U).Adj x y ↔ G.Adj x y ∧ x ∉ U ∧ y ∉ U := Iff.rfl

theorem outsideGraph_le (G : SimpleGraph V) (U : Finset V) : outsideGraph G U ≤ G :=
  fun _ _ h ↦ h.1

variable [Fintype V] [DecidableEq V]

/-- An endpoint of an outside edge really lies outside the reservoir. -/
theorem outside_of_mem_edge (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {e : Sym2 V} (he : e ∈ (outsideGraph G U).edgeFinset) {z : V} (hz : z ∈ e) : z ∉ U := by
  induction e using Sym2.ind with
  | _ x y =>
    have ha : G.Adj x y ∧ x ∉ U ∧ y ∉ U :=
      (outsideGraph G U).mem_edgeFinset.mp he
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ha.2.1
    · exact ha.2.2

/-- Balanced Lovasz paths, already transferred to the actual original graph. -/
theorem exists_outside_paths (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∃ k ≤ Fintype.card V, ∃ a b : Fin k → V, ∃ p : ∀ i, G.Walk (a i) (b i),
      (∀ i, (p i).IsPath) ∧ (∀ i, a i ≠ b i) ∧
      (∀ i z, z ∈ (p i).support → z ∉ U) ∧
      (∀ e, e ∈ (outsideGraph G U).edgeFinset ↔ ∃ i, e ∈ (p i).edges) ∧
      Pairwise (fun i j ↦ Disjoint (pathEdges (p i)) (pathEdges (p j))) ∧
      ∀ v, (∑ i, ((if a i = v then 1 else 0) + (if b i = v then 1 else 0))) ≤ 2 := by
  classical
  obtain ⟨k, hk, P, hcover0, hend⟩ := Lovasz.balanced_path_decomposition (outsideGraph G U)
  have hcover : Lovasz.Covers P (outsideGraph G U).edgeFinset := by
    constructor
    · intro e
      simpa only [SimpleGraph.mem_edgeFinset] using hcover0.1 e
    · exact hcover0.2
  have htrans (i : Fin k) : ∀ e, e ∈ (P i).walk.edges → e ∈ G.edgeSet := by
    intro e he
    apply SimpleGraph.edgeSet_mono (outsideGraph_le G U)
    apply (outsideGraph G U).mem_edgeFinset.mp
    exact (hcover.1 e).mpr ⟨i, by simpa only [Lovasz.PathPiece.edgeFinset,
      List.mem_toFinset] using he⟩
  let p (i : Fin k) := (P i).walk.transfer G (htrans i)
  refine ⟨k, hk, (fun i ↦ (P i).first), (fun i ↦ (P i).last), p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (P i).simple.transfer (htrans i)
  · intro i
    exact (P i).nontrivial
  · intro i z hz
    have hn : ¬ (p i).Nil := Walk.not_nil_of_ne (P i).nontrivial
    obtain ⟨e, he, hze⟩ := Walk.mem_support_iff_exists_mem_edges_of_not_nil hn |>.mp hz
    apply outside_of_mem_edge G U ?_ hze
    exact (hcover.1 e).mpr ⟨i, by simpa only [p, Walk.edges_transfer,
      Lovasz.PathPiece.edgeFinset, List.mem_toFinset] using he⟩
  · intro e
    simpa only [p, Walk.edges_transfer, Lovasz.PathPiece.edgeFinset, List.mem_toFinset]
      using hcover.1 e
  · intro i j hij
    simpa only [p, pathEdges, Walk.edges_transfer, Lovasz.PathPiece.edgeFinset]
      using hcover.2 i j hij
  · simpa only [Lovasz.endpointCount] using hend

/-- The edge count of any finite graph with vertex cover U is at most |U| n. -/
theorem card_edges_le_cover_mul (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V)
    (hcover : ∀ x y, H.Adj x y → x ∈ U ∨ y ∈ U) :
    H.edgeFinset.card ≤ U.card * Fintype.card V := by
  let T := (H.interedges U Finset.univ).image (fun xy ↦ s(xy.1, xy.2))
  have hs : H.edgeFinset ⊆ T := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj := H.mem_edgeFinset.mp he
      rcases hcover x y hadj with hx | hy
      · exact Finset.mem_image.mpr ⟨(x,y), H.mem_interedges_iff.mpr
          ⟨hx, Finset.mem_univ y, hadj⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨(y,x), H.mem_interedges_iff.mpr
          ⟨hy, Finset.mem_univ x, hadj.symm⟩, Sym2.eq_swap⟩
  calc
    _ ≤ T.card := Finset.card_le_card hs
    _ ≤ (H.interedges U Finset.univ).card := Finset.card_image_le
    _ ≤ U.card * Finset.univ.card := H.card_interedges_le_mul _ _
    _ = _ := by rw [Finset.card_univ]

omit [Fintype V] in
/-- Walk subgraph edge sets agree with their explicit finite original footprints. -/
theorem edgeSet_toSubgraph_eq_pathEdges {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    p.toSubgraph.edgeSet = (pathEdges p : Set (Sym2 V)) := by
  ext e
  simp only [Walk.mem_edges_toSubgraph, Finset.mem_coe, mem_pathEdges]

open scoped Classical in
/-- Exact CFS closure: at most n genuine cycles cover every outside-outside
edge, and the remaining original edges have vertex cover U. -/
theorem exists_cycle_packing_of_router (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (L : ℕ)
    (hrouter : Router (G := G) U L (Fintype.card V * L)) :
    ∃ (R : SimpleGraph V) (D : Finset G.Subgraph),
      R ≤ G ∧
      (∀ H ∈ D, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∧
      Set.PairwiseDisjoint (D : Set G.Subgraph) Subgraph.edgeSet ∧
      (∀ H ∈ D, Disjoint H.edgeSet R.edgeSet) ∧
      R.edgeSet ∪ (⋃ H ∈ D, H.edgeSet) = G.edgeSet ∧
      D.card ≤ Fintype.card V ∧
      (∀ x y, R.Adj x y → x ∈ U ∨ y ∈ U) ∧
      R.edgeFinset.card ≤ U.card * Fintype.card V := by
  classical
  obtain ⟨k, hk, a, b, p, hp, hne, hout, hcover, hdisj, hend⟩ := exists_outside_paths G U
  have ha (i : Fin k) : a i ∉ U := hout i _ (p i).start_mem_support
  have hb (i : Fin k) : b i ∉ U := hout i _ (p i).end_mem_support
  have hend' (v : V) : (∑ i, ((if b i = v then 1 else 0) +
      (if a i = v then 1 else 0))) ≤ 2 := by
    simpa only [Nat.add_comm] using hend v
  obtain ⟨q, hq⟩ := exists_pairwise_routes (G := G) (U := U) (L := L)
    (a := b) (b := a) hb ha (fun i ↦ Ne.symm (hne i)) hend'
    (by simpa only [Fintype.card_fin] using Nat.mul_le_mul_right L hk) hrouter
  let c (i : Fin k) := (p i).append (q i).walk
  have hc (i : Fin k) : (c i).IsCycle := isCycle_close (hp i) (hout i) (q i)
  have hcd (i j : Fin k) (hij : i ≠ j) :
      Disjoint (pathEdges (c i)) (pathEdges (c j)) := by
    simp only [c, pathEdges, Walk.edges_append, List.toFinset_append,
      Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hdisj hij, (disjoint_outside_reservoir (p j) (hout j) (q i)).symm⟩,
      disjoint_outside_reservoir (p i) (hout i) (q j), hq hij⟩
  let D : Finset G.Subgraph := Finset.univ.image (fun i ↦ (c i).toSubgraph)
  let F := Finset.univ.biUnion (fun i ↦ pathEdges (c i))
  let R := G.deleteEdges (F : Set (Sym2 V))
  have hfoot : (⋃ H ∈ D, H.edgeSet) = (F : Set (Sym2 V)) := by
    ext e
    constructor
    · intro he
      obtain ⟨H, hH, heH⟩ := Set.mem_iUnion₂.mp he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by
        simpa only [edgeSet_toSubgraph_eq_pathEdges, Finset.mem_coe] using heH⟩
    · intro he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      refine Set.mem_iUnion₂.mpr ⟨(c i).toSubgraph,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      simpa only [edgeSet_toSubgraph_eq_pathEdges, Finset.mem_coe] using hei
  have hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet := by
    intro e he
    obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
    exact (c i).edges_subset_edgeSet ((mem_pathEdges _ _).mp hei)
  have hRcover : ∀ x y, R.Adj x y → x ∈ U ∨ y ∈ U := by
    intro x y hxy
    simp only [R, SimpleGraph.deleteEdges_adj] at hxy
    by_contra! hn
    have he : s(x,y) ∈ (outsideGraph G U).edgeFinset :=
      (outsideGraph G U).mem_edgeFinset.mpr ⟨hxy.1, hn.1, hn.2⟩
    obtain ⟨i, hi⟩ := (hcover _).mp he
    apply hxy.2
    apply Finset.mem_biUnion.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp only [mem_pathEdges, c, Walk.edges_append, List.mem_append]
    exact Or.inl hi
  refine ⟨R, D, G.deleteEdges_le _, ?_, ?_, ?_, ?_, ?_, hRcover,
    by simpa only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] using
      card_edges_le_cover_mul R U hRcover⟩
  · intro H hH
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    refine ⟨(c i).toSubgraph_connected.coe, ?_⟩
    intro v
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard,
      (hc i).ncard_neighborSet_toSubgraph_eq_two ((c i).mem_verts_toSubgraph.mp v.property)]
  · intro H hH J hJ hHJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hH
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hJ
    have hij : i ≠ j := fun h ↦ hHJ (congrArg (fun i ↦ (c i).toSubgraph) h)
    change Disjoint (c i).toSubgraph.edgeSet (c j).toSubgraph.edgeSet
    simpa only [edgeSet_toSubgraph_eq_pathEdges, Finset.disjoint_coe] using hcd i j hij
  · intro H hH
    have hHF : H.edgeSet ⊆ (F : Set (Sym2 V)) := by
      rw [← hfoot]
      exact Set.subset_iUnion₂_of_subset H hH (Set.Subset.refl _)
    change Disjoint H.edgeSet (G.deleteEdges (F : Set (Sym2 V))).edgeSet
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact Set.disjoint_sdiff_right.mono_left hHF
  · change (G.deleteEdges (F : Set (Sym2 V))).edgeSet ∪ _ = _
    rw [SimpleGraph.edgeSet_deleteEdges, hfoot]
    exact Set.sdiff_union_of_subset hFG
  · exact (Finset.card_image_le.trans (by simpa only [Finset.card_univ,
      Fintype.card_fin] using hk))


end CFSClosure21
