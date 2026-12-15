import Submission.GreedyUpper184

/-!
# Reduction of Erdős 184 to even graphs

This file establishes conditional reductions, not the conjectured linear bound.
An even graph is one whose vertex degrees are all even.  The proofs do not use
`Erdos184.erdos_184` or its purported disproof.
-/

open SimpleGraph
set_option linter.style.openClassical false
open scoped Classical

namespace Erdos184.EvenReduction

universe u

/-- All degrees of a finite graph are even; isolated vertices are permitted. -/
def EvenGraph {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ v : V, Even (G.degree v)

/-- Evenness is independent of the particular finite-neighbor instances used
to calculate degrees. -/
theorem evenGraph_iff_even_degrees {V : Type u} [Fintype V] (G : SimpleGraph V)
    [hl : G.LocallyFinite] :
    EvenGraph G ↔ ∀ v : V, Even (@SimpleGraph.degree V G v (hl v)) := by
  classical
  simp only [EvenGraph, SimpleGraph.degree, neighborFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard]

/-- Degree is additive for disjoint graphs on the same vertex type. -/
theorem degree_sup_of_disjoint {V : Type u} [Fintype V]
    {G H : SimpleGraph V} (h : Disjoint G H) (v : V) :
    (G ⊔ H).degree v = G.degree v + H.degree v := by
  classical
  change ((G ⊔ H).neighborFinset v).card =
    (G.neighborFinset v).card + (H.neighborFinset v).card
  rw [neighborFinset_sup_of_disjoint v h, Finset.card_disjUnion]

/-- Degree is additive when a spanning subgraph is removed. -/
theorem degree_sdiff_add {V : Type u} [Fintype V]
    {G H : SimpleGraph V} (h : H ≤ G) (v : V) :
    (G \ H).degree v + H.degree v = G.degree v := by
  classical
  change ((G \ H).neighborFinset v).card + (H.neighborFinset v).card =
    (G.neighborFinset v).card
  rw [neighborFinset_sdiff]
  apply Finset.card_sdiff_add_card_eq_card
  intro w hw
  rw [mem_neighborFinset] at hw ⊢
  exact h hw

/-- Edge-disjoint even graphs have an even union. -/
theorem even_sup_of_disjoint {V : Type u} [Fintype V]
    {G H : SimpleGraph V} (h : Disjoint G H)
    (hG : EvenGraph G) (hH : EvenGraph H) : EvenGraph (G ⊔ H) := by
  classical
  intro v
  have hd := degree_sup_of_disjoint h v
  have he := (hG v).add (hH v)
  simp only [SimpleGraph.degree, neighborFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard] at hd he ⊢
  rw [hd]
  exact he

/-- Removing an even spanning subgraph from an even graph preserves parity. -/
theorem even_sdiff {V : Type u} [Fintype V]
    {G H : SimpleGraph V} (h : H ≤ G)
    (hG : EvenGraph G) (hH : EvenGraph H) : EvenGraph (G \ H) := by
  classical
  intro v
  have hd := degree_sdiff_add h v
  have hg := hG v
  have hh := hH v
  simp only [SimpleGraph.degree, neighborFinset, Set.toFinset_card,
    Set.fintypeCard_eq_ncard] at hd hg hh ⊢
  have hs : Even (((G \ H).neighborSet v).ncard + (H.neighborSet v).ncard) := by
    rw [hd]
    exact hg
  exact (Nat.even_add.mp hs).mpr hh

/-- A simple cycle, extended by isolated vertices, has even degrees. -/
theorem cycle_spanning_even {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    EvenGraph c.toSubgraph.spanningCoe := by
  intro x
  have hr : c.toSubgraph.coe.IsRegularOfDegree 2 := by
    intro w
    rw [Subgraph.coe_degree, Subgraph.degree]
    have hh : (c.toSubgraph.neighborSet w.val).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp w.property)
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh
  have he := Independent.cycle_piece_even_incidence G c.toSubgraph hr x
  have hi : (c.toSubgraph.incidenceSet x).ncard = c.toSubgraph.spanningCoe.degree x := by
    have hset : c.toSubgraph.incidenceSet x = c.toSubgraph.spanningCoe.incidenceSet x := rfl
    rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_card, card_incidenceSet_eq_degree]
  rwa [hi] at he

/-- An acyclic graph has at most one edge per ambient vertex. -/
theorem acyclic_edge_bound {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V := by
  have h := GreedyUpper.edge_bound_of_no_long_cycle G 1 (by omega)
    (fun _ c hc ↦ (hG c hc).elim)
  simpa using h

/-- A forest on `n` vertices has at most `n-1` edges, including the
empty-vertex case.  For a nonempty vertex type, extend it to a spanning tree. -/
theorem acyclic_edge_bound_sub_one {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) : G.edgeFinset.card ≤ Fintype.card V - 1 := by
  classical
  by_cases hn : Nonempty V
  · let : Nonempty V := hn
    have htop : (⊤ : SimpleGraph V).Connected := connected_top
    obtain ⟨T, hGT, _, hT⟩ :=
      htop.exists_isTree_le_of_le_of_isAcyclic (H := G) le_top hG
    have he : G.edgeFinset.card ≤ T.edgeFinset.card :=
      Finset.card_le_card (edgeFinset_mono hGT)
    have hc : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
    omega
  · have hz : Fintype.card V = 0 := by
      by_contra h
      exact hn (Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero h))
    have hc := G.card_edgeFinset_le_card_choose_two
    rw [hz] at hc ⊢
    simpa using hc

/-- A finite even forest is edgeless. -/
theorem even_acyclic_eq_bot {V : Type u} [Fintype V] (G : SimpleGraph V)
    (he : EvenGraph G) (ha : G.IsAcyclic) : G = ⊥ := by
  classical
  by_contra hbot
  have hex : ∃ v w, G.Adj v w := by
    by_contra hn
    apply hbot
    ext v w
    simp only [bot_adj, iff_false]
    exact fun hvw ↦ hn ⟨v, w, hvw⟩
  obtain ⟨v, w, hvw⟩ := hex
  let S : Set V := G.support
  let H : SimpleGraph S := G.induce S
  have : Nonempty S := ⟨⟨v, (G.degree_pos_iff_mem_support v).mp hvw.degree_pos_left⟩⟩
  have hmin : ∀ x : S, 1 + 1 ≤ H.degree x := by
    intro x
    have hp : 0 < G.degree x.val := (G.degree_pos_iff_mem_support x.val).mpr x.property
    have hev := he x.val
    have hh : H.degree x = G.degree x.val := G.degree_induce_support x
    rw [hh]
    rcases hev with ⟨k, hk⟩
    omega
  obtain ⟨x, c, hc, -⟩ := GreedyUpper.long_cycle_of_min_degree H 1 (by omega) hmin
  let f : H →g G := ⟨Subtype.val, fun h ↦ h⟩
  exact ha (c.map f) (hc.map Subtype.val_injective)

/-- Greedily remove edge-disjoint cycles until a forest remains.  The forest
has at most `n` edges, and its edge complement in the original graph is even. -/
theorem exists_forest_even_complement {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      F.edgeFinset.card ≤ Fintype.card V ∧ EvenGraph (G \ F) := by
  classical
  have aux : ∀ m : ℕ, ∀ H : SimpleGraph V, H.edgeSet.ncard = m →
      ∃ F : SimpleGraph V, F ≤ H ∧ F.IsAcyclic ∧
        F.edgeFinset.card ≤ Fintype.card V ∧ EvenGraph (H \ F) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H hm
      by_cases ha : H.IsAcyclic
      · refine ⟨H, le_rfl, ha, acyclic_edge_bound H ha, ?_⟩
        simp only [sdiff_self]
        intro x
        simp [SimpleGraph.degree]
      · have hc : ∃ (v : V) (c : H.Walk v v), c.IsCycle := by
          by_contra hn
          apply ha
          intro v c hc
          exact hn ⟨v, c, hc⟩
        obtain ⟨v, c, hc⟩ := hc
        let C : SimpleGraph V := c.toSubgraph.spanningCoe
        let R : SimpleGraph V := H.deleteEdges c.edgeSet
        have hC : C ≤ H := c.toSubgraph.spanningCoe_le
        have hR : R = H \ C := by
          have hh := deleteEdges_edgeSet H C
          simpa [R, C] using hh
        have hdecr : R.edgeSet.ncard + c.length = H.edgeSet.ncard := by
          simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using
            GreedyUpper.card_delete_cycle H c hc
        have hlt : R.edgeSet.ncard < m := by
          have hp := hc.three_le_length
          omega
        obtain ⟨F, hFR, hFa, hFc, hFe⟩ := ih R.edgeSet.ncard hlt R rfl
        have hFH : F ≤ H := hFR.trans (H.deleteEdges_le _)
        have hdisj : Disjoint C (R \ F) := by
          apply Disjoint.mono_right (sdiff_le : R \ F ≤ R)
          rw [hR]
          exact disjoint_sdiff_self_right
        have hsplit : H \ F = C ⊔ (R \ F) := by
          ext a b
          simp only [sdiff_adj, sup_adj]
          have hca : C.Adj a b → H.Adj a b := fun h ↦ hC h
          have hfa : F.Adj a b → R.Adj a b := fun h ↦ hFR h
          have hra : R.Adj a b ↔ H.Adj a b ∧ ¬ C.Adj a b := by rw [hR]; rfl
          tauto
        refine ⟨F, hFH, hFa, hFc, ?_⟩
        rw [hsplit]
        exact even_sup_of_disjoint hdisj (cycle_spanning_even H c hc) hFe
  exact aux G.edgeSet.ncard G rfl

/-- At most `n` individual edges can be deleted to leave an even graph.  The
deleted edges themselves form an acyclic graph. -/
theorem delete_at_most_card_vertices_to_even {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset (Sym2 V), S ⊆ G.edgeFinset ∧
      S.card ≤ Fintype.card V ∧
      (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic ∧
      EvenGraph (G.deleteEdges (S : Set (Sym2 V))) := by
  classical
  obtain ⟨F, hFG, hFa, hFc, hFe⟩ := exists_forest_even_complement G
  refine ⟨F.edgeFinset, edgeFinset_mono hFG, hFc, ?_, ?_⟩
  · simpa using hFa
  · simpa using hFe

/-- The forest in the parity reduction can in fact be chosen with at most
`n-1` edges (with natural-number subtraction, including `n=0`). -/
theorem exists_forest_even_complement_sharp {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsAcyclic ∧
      F.edgeFinset.card ≤ Fintype.card V - 1 ∧ EvenGraph (G \ F) := by
  obtain ⟨F, hFG, hFa, _, hFe⟩ := exists_forest_even_complement G
  exact ⟨F, hFG, hFa, acyclic_edge_bound_sub_one F hFa, hFe⟩

/-- A graph on `n` vertices can be made even by deleting the edges of a forest
with at most `n-1` edges. -/
theorem delete_at_most_card_vertices_sub_one_to_even {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    ∃ S : Finset (Sym2 V), S ⊆ G.edgeFinset ∧
      S.card ≤ Fintype.card V - 1 ∧
      (fromEdgeSet (S : Set (Sym2 V))).IsAcyclic ∧
      EvenGraph (G.deleteEdges (S : Set (Sym2 V))) := by
  classical
  obtain ⟨F, hFG, hFa, hFc, hFe⟩ := exists_forest_even_complement_sharp G
  refine ⟨F.edgeFinset, edgeFinset_mono hFG, hFc, ?_, ?_⟩
  · simpa using hFa
  · simpa using hFe

/-- Reinterpret a subgraph in a larger graph on the same vertex type.  The
vertices, adjacency, edge set, and intrinsic graph are unchanged. -/
def liftPiece {V : Type u} {R G : SimpleGraph V} (h : R ≤ G)
    (K : R.Subgraph) : G.Subgraph where
  verts := K.verts
  Adj := K.Adj
  adj_sub := fun hk ↦ h (K.adj_sub hk)
  edge_vert := K.edge_vert
  symm := K.symm

@[simp] theorem liftPiece_edgeSet {V : Type u} {R G : SimpleGraph V}
    (h : R ≤ G) (K : R.Subgraph) : (liftPiece h K).edgeSet = K.edgeSet := rfl

@[simp] theorem liftPiece_coe {V : Type u} {R G : SimpleGraph V}
    (h : R ≤ G) (K : R.Subgraph) : (liftPiece h K).coe = K.coe := rfl

/-- Reinterpreting a family in a supergraph preserves its union of edges. -/
theorem liftPieces_edge_union {V : Type u} {R G : SimpleGraph V} (h : R ≤ G)
    (D : Finset R.Subgraph) :
    (⋃ K ∈ D.image (liftPiece h), K.edgeSet) = ⋃ K ∈ D, K.edgeSet := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨K, hK, rfl⟩, he⟩
    exact ⟨K, hK, he⟩
  · rintro ⟨K, hK, he⟩
    exact ⟨liftPiece h K, ⟨K, hK, rfl⟩, he⟩

/-- Reinterpreting a decomposition in a supergraph preserves disjointness. -/
theorem liftPieces_pairwise {V : Type u} {R G : SimpleGraph V} (h : R ≤ G)
    (D : Finset R.Subgraph) (hd : IsDecomposition R D) :
    (D.image (liftPiece h) : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) := by
  intro K hK L hL hKL
  obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
  obtain ⟨L₀, hL₀, rfl⟩ := Finset.mem_image.mp hL
  have hne : K₀ ≠ L₀ := fun he ↦ hKL (congrArg (liftPiece h) he)
  change Disjoint (liftPiece h K₀).edgeSet (liftPiece h L₀).edgeSet
  rw [liftPiece_edgeSet, liftPiece_edgeSet]
  exact hd.1 hK₀ hL₀ hne

/-- A single family in a supergraph can only cover edges of the original graph. -/
theorem liftPieces_edge_subset {V : Type u} {R G : SimpleGraph V} (h : R ≤ G)
    (D : Finset R.Subgraph) (K : G.Subgraph) (hK : K ∈ D.image (liftPiece h)) :
    K.edgeSet ⊆ R.edgeSet := by
  obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
  simpa only [liftPiece_edgeSet] using K₀.edgeSet_subset

/-- Merge decompositions of edge-disjoint spanning graphs, without increasing
the total number of pieces. -/
theorem merge_disjoint_decompositions {V : Type u} {A B G : SimpleGraph V}
    (hA : A ≤ G) (hB : B ≤ G) (hdisj : Disjoint A B) (hcover : A ⊔ B = G)
    (DA : Finset A.Subgraph) (DB : Finset B.Subgraph)
    (hDA : IsDecomposition A DA) (hDB : IsDecomposition B DB) :
    IsDecomposition G (DA.image (liftPiece hA) ∪ DB.image (liftPiece hB)) ∧
      (DA.image (liftPiece hA) ∪ DB.image (liftPiece hB)).card ≤ DA.card + DB.card := by
  classical
  let PA := DA.image (liftPiece hA)
  let PB := DB.image (liftPiece hB)
  have hpa := liftPieces_pairwise hA DA hDA
  have hpb := liftPieces_pairwise hB DB hDB
  have hcross : ∀ K ∈ PA, ∀ L ∈ PB, Disjoint K.edgeSet L.edgeSet := by
    intro K hK L hL
    exact (disjoint_edgeSet.mpr hdisj).mono
      (liftPieces_edge_subset hA DA K hK) (liftPieces_edge_subset hB DB L hL)
  constructor
  · constructor
    · intro K hK L hL hKL
      rcases Finset.mem_union.mp hK with hK | hK <;>
        rcases Finset.mem_union.mp hL with hL | hL
      · exact hpa hK hL hKL
      · exact hcross K hK L hL
      · exact (hcross L hL K hK).symm
      · exact hpb hK hL hKL
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_union]
      constructor
      · rintro ⟨K, _, heK⟩
        exact K.edgeSet_subset heK
      · intro heG
        have heAB : e ∈ A.edgeSet ∪ B.edgeSet := by
          rw [← edgeSet_sup, hcover]
          exact heG
        rcases heAB with heA | heB
        · have hePA : e ∈ ⋃ K ∈ PA, K.edgeSet := by
            rw [liftPieces_edge_union hA DA, hDA.2]
            exact heA
          simp only [Set.mem_iUnion] at hePA
          obtain ⟨K, hK, heK⟩ := hePA
          exact ⟨K, Or.inl hK, heK⟩
        · have hePB : e ∈ ⋃ K ∈ PB, K.edgeSet := by
            rw [liftPieces_edge_union hB DB, hDB.2]
            exact heB
          simp only [Set.mem_iUnion] at hePB
          obtain ⟨K, hK, heK⟩ := hePB
          exact ⟨K, Or.inr hK, heK⟩
  · calc
      (PA ∪ PB).card ≤ PA.card + PB.card := Finset.card_union_le _ _
      _ ≤ DA.card + DB.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- The finite-family version of the reduction: any cycle/edge decomposition
of an even graph combines with at most `n-1` single edges to decompose `G`. -/
theorem reduce_to_even_graph {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ E F : SimpleGraph V, E ≤ G ∧ F ≤ G ∧ EvenGraph E ∧ F.IsAcyclic ∧
      F.edgeFinset.card ≤ Fintype.card V - 1 ∧ Disjoint E F ∧ E ⊔ F = G ∧
      ∀ D : Finset E.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) → IsDecomposition E D →
        ∃ D' : Finset G.Subgraph,
          (∀ K ∈ D', IsCycleOrEdge K.coe) ∧ IsDecomposition G D' ∧
          D'.card ≤ D.card + F.edgeFinset.card := by
  classical
  obtain ⟨F, hFG, hFa, hFc, hFe⟩ := exists_forest_even_complement_sharp G
  let E : SimpleGraph V := G \ F
  have hEG : E ≤ G := sdiff_le
  have hdisj : Disjoint E F := disjoint_sdiff_self_left
  have hcover : E ⊔ F = G := sdiff_sup_cancel hFG
  refine ⟨E, F, hEG, hFG, hFe, hFa, hFc, hdisj, hcover, ?_⟩
  intro D hgood hd
  let DF := CounterexampleAnalysis.edgePieces F
  have hDF := CounterexampleAnalysis.edgePieces_isDecomposition F
  have hm := merge_disjoint_decompositions hEG hFG hdisj hcover D DF hd hDF
  refine ⟨D.image (liftPiece hEG) ∪ DF.image (liftPiece hFG), ?_, hm.1, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      change IsCycleOrEdge K₀.coe
      exact hgood K₀ hK₀
    · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      change IsCycleOrEdge K₀.coe
      exact CounterexampleAnalysis.edgePieces_are_edges F K₀ hK₀
  · calc
      _ ≤ D.card + DF.card := hm.2
      _ = D.card + F.edgeFinset.card := by rw [CounterexampleAnalysis.edgePieces_card]

/-- A cycle piece is connected and 2-regular on its own vertex type. -/
def IsCycleGraph {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 2

/-- The intrinsic cycle condition is independent of the finite-neighbor
instances chosen to calculate degrees. -/
theorem isCycleGraph_iff_connected_regular {V : Type u} [Fintype V] (G : SimpleGraph V)
    [hl : G.LocallyFinite] :
    IsCycleGraph G ↔ G.Connected ∧ @IsRegularOfDegree V G hl 2 := by
  classical
  simp only [IsCycleGraph, IsRegularOfDegree, SimpleGraph.degree, neighborFinset,
    Set.toFinset_card, Set.fintypeCard_eq_ncard]

/-- Even graphs have cycle/edge decompositions with a fixed linear constant. -/
def UniformEvenMixedBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

/-- The stronger-looking, cycle-only hypothesis on even graphs. -/
def UniformEvenCycleBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleGraph K.coe) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

/-- A bound `C*n` for even graphs yields `(C+1)*n` for all graphs. -/
theorem even_mixed_bound_implies_all {C : ℝ}
    (h : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ (C + 1) * (Fintype.card V : ℝ) := by
  intro V _ _ G
  obtain ⟨E, F, hEG, hFG, hE, hFa, hFc, hdisj, hcover, hcombine⟩ :=
    reduce_to_even_graph G
  obtain ⟨D, hgood, hd, hb⟩ := h E hE
  obtain ⟨D', hgood', hd', hsize⟩ := hcombine D hgood hd
  refine ⟨D', hgood', hd', ?_⟩
  have hsize' : D'.card ≤ D.card + Fintype.card V := by
    exact hsize.trans (Nat.add_le_add_left (hFc.trans (Nat.sub_le _ _)) _)
  have hs : (D'.card : ℝ) ≤ (D.card : ℝ) + (Fintype.card V : ℝ) := by exact_mod_cast hsize'
  calc
    _ ≤ (D.card : ℝ) + (Fintype.card V : ℝ) := hs
    _ ≤ C * (Fintype.card V : ℝ) + Fintype.card V := by linarith [hb]
    _ = (C + 1) * (Fintype.card V : ℝ) := by ring

/-- The exact Erdős 184 proposition is equivalent to a uniform linear bound
restricted to even graphs, still allowing cycles and singleton edges. -/
theorem erdos_184_iff_even_mixed :
    (type_of% @Erdos184.erdos_184.{u}) ↔ UniformEvenMixedBound.{u} := by
  rw [Independent.iff_uniform_linear_bound]
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun G _ ↦ h G⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C + 1, by linarith, ?_⟩
    exact even_mixed_bound_implies_all h

/-- The proposed cycle-only hypothesis implies the exact specification, with
at most one extra singleton piece per ambient vertex. -/
theorem erdos_184_of_even_cycles (h : UniformEvenCycleBound.{u}) :
    (type_of% @Erdos184.erdos_184.{u}) := by
  apply erdos_184_iff_even_mixed.mpr
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  intro V _ _ G he
  obtain ⟨D, hg, hd, hb⟩ := h G he
  refine ⟨D, ?_, hd, hb⟩
  intro K hK
  exact Or.inl (hg K hK)

/-- The subgraph traced out by an ordinary simple cycle is a cycle piece. -/
theorem cycle_walk_is_cycle_graph {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle) : IsCycleGraph c.toSubgraph.coe := by
  refine ⟨c.toSubgraph_connected.coe, ?_⟩
  intro w
  rw [Subgraph.coe_degree, Subgraph.degree]
  have hh : (c.toSubgraph.neighborSet w.val).ncard = 2 :=
    hc.ncard_neighborSet_toSubgraph_eq_two (c.mem_verts_toSubgraph.mp w.property)
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hh

/-- A cycle piece contains no isolated vertices of its own. -/
theorem cycle_piece_no_isolated {V : Type u} [Fintype V] (G : SimpleGraph V)
    (K : G.Subgraph) (hK : IsCycleGraph K.coe) : K.verts = K.support := by
  let hl : K.coe.LocallyFinite := fun x ↦
    @Subtype.fintype K.verts (fun w ↦ w ∈ K.coe.neighborSet x)
      (fun _ ↦ Classical.propDecidable _) inferInstance
  have hr : @IsRegularOfDegree _ K.coe hl 2 := hK.2
  have ht := @CounterexampleAnalysis.supportTrim_eq_of_regular V G K hl hr
  have hv := CounterexampleAnalysis.supportTrim_verts G K
  rwa [ht] at hv

/-- The intrinsic cycle-piece condition is equivalent to being the exact
subgraph traced out by an ordinary simple cycle walk in the ambient graph. -/
theorem cycle_piece_iff_walk {V : Type u} [Fintype V] (G : SimpleGraph V)
    (K : G.Subgraph) :
    IsCycleGraph K.coe ↔ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.toSubgraph = K := by
  constructor
  · intro hK
    let hl : K.coe.LocallyFinite := fun x ↦
      @Subtype.fintype K.verts (fun w ↦ w ∈ K.coe.neighborSet x)
        (fun _ ↦ Classical.propDecidable _) inferInstance
    have hr : @IsRegularOfDegree _ K.coe hl 2 := hK.2
    obtain ⟨v, c, hc, he⟩ :=
      @Independent.cycle_piece_is_ambient_cycle V _ G K hl hK.1 hr
    have ha : c.toSubgraph.Adj = K.Adj := by
      funext a b
      apply propext
      rw [← Subgraph.mem_edgeSet, he, Subgraph.mem_edgeSet]
    have hs : c.toSubgraph.support = K.support := by
      ext a
      simp only [Subgraph.mem_support]
      rw [ha]
    have hv : c.toSubgraph.verts = K.verts := by
      rw [cycle_piece_no_isolated G c.toSubgraph (cycle_walk_is_cycle_graph G c hc),
        cycle_piece_no_isolated G K hK]
      exact hs
    exact ⟨v, c, hc, Subgraph.ext hv ha⟩
  · rintro ⟨v, c, hc, rfl⟩
    exact cycle_walk_is_cycle_graph G c hc

/-- Deleting the edges of a simple cycle preserves the parity of an even graph. -/
theorem even_delete_cycle {V : Type u} [Fintype V] (G : SimpleGraph V)
    (he : EvenGraph G) {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    EvenGraph (G.deleteEdges c.edgeSet) := by
  let C := c.toSubgraph.spanningCoe
  have hR : G.deleteEdges c.edgeSet = G \ C := by
    have hh := deleteEdges_edgeSet G C
    simpa [C] using hh
  rw [hR]
  exact even_sdiff c.toSubgraph.spanningCoe_le he (cycle_spanning_even G c hc)

/-- Add a simple cycle to a cycle-only decomposition of the remaining graph. -/
theorem add_cycle_to_cycle_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V)
    {v : V} (c : G.Walk v v) (hc : c.IsCycle)
    (D : Finset (G.deleteEdges c.edgeSet).Subgraph)
    (hg : ∀ K ∈ D, IsCycleGraph K.coe)
    (hd : IsDecomposition (G.deleteEdges c.edgeSet) D) :
    ∃ D' : Finset G.Subgraph,
      (∀ K ∈ D', IsCycleGraph K.coe) ∧ IsDecomposition G D' ∧
      D'.card ≤ D.card + 1 := by
  classical
  let R := G.deleteEdges c.edgeSet
  let hRG : R ≤ G := G.deleteEdges_le c.edgeSet
  let E : Finset G.Subgraph := D.image (liftPiece hRG)
  have hdisj : (E : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) :=
    liftPieces_pairwise hRG D hd
  have hcross : ∀ K ∈ E, Disjoint c.toSubgraph.edgeSet K.edgeSet := by
    intro K hK
    apply Set.disjoint_left.mpr
    intro e heC heK
    have heR := liftPieces_edge_subset hRG D K hK heK
    have hn : e ∉ c.edgeSet := (show e ∈ G.edgeSet \ c.edgeSet by simpa [R] using heR).2
    apply hn
    simpa using heC
  refine ⟨insert c.toSubgraph E, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK
    · exact cycle_walk_is_cycle_graph G c hc
    · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      change IsCycleGraph K₀.coe
      exact hg K₀ hK₀
  · constructor
    · intro K hK L hL hKL
      rcases Finset.mem_insert.mp hK with rfl | hK
      · rcases Finset.mem_insert.mp hL with hL | hL
        · exact (hKL hL.symm).elim
        · exact hcross L hL
      · rcases Finset.mem_insert.mp hL with rfl | hL
        · exact (hcross K hK).symm
        · exact hdisj hK hL hKL
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨K, _, heK⟩
        exact K.edgeSet_subset heK
      · intro heG
        by_cases heC : e ∈ c.edgeSet
        · refine ⟨c.toSubgraph, Finset.mem_insert_self _ _, ?_⟩
          simpa using heC
        · have heR : e ∈ R.edgeSet := by simp [R, heG, heC]
          have heE : e ∈ ⋃ K ∈ E, K.edgeSet := by
            rw [liftPieces_edge_union hRG D, hd.2]
            exact heR
          simp only [Set.mem_iUnion] at heE
          obtain ⟨K, hK, heK⟩ := heE
          exact ⟨K, Finset.mem_insert_of_mem hK, heK⟩
  · calc
      (insert c.toSubgraph E).card ≤ E.card + 1 := Finset.card_insert_le _ _
      _ ≤ D.card + 1 := Nat.add_le_add_right Finset.card_image_le _

/-- Every finite even graph admits a cycle-only decomposition.  The number of
cycles is at most one third of the number of its edges. -/
theorem even_graph_cycle_decomposition {V : Type u} [Fintype V]
    (G : SimpleGraph V) (he : EvenGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleGraph K.coe) ∧ IsDecomposition G D ∧
      3 * D.card ≤ G.edgeFinset.card := by
  classical
  have aux : ∀ m : ℕ, ∀ H : SimpleGraph V, H.edgeSet.ncard = m → EvenGraph H →
      ∃ D : Finset H.Subgraph,
        (∀ K ∈ D, IsCycleGraph K.coe) ∧ IsDecomposition H D ∧ 3 * D.card ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro H hm heH
      by_cases hbot : H = ⊥
      · refine ⟨∅, by simp, (CounterexampleAnalysis.empty_decomposition_iff H).mpr hbot, ?_⟩
        simp
      · have ha : ¬H.IsAcyclic := fun hacyc ↦ hbot (even_acyclic_eq_bot H heH hacyc)
        have hex : ∃ (v : V) (c : H.Walk v v), c.IsCycle := by
          by_contra hn
          apply ha
          intro v c hc
          exact hn ⟨v, c, hc⟩
        obtain ⟨v, c, hc⟩ := hex
        let R := H.deleteEdges c.edgeSet
        have hdecr : R.edgeSet.ncard + c.length = H.edgeSet.ncard := by
          simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using
            GreedyUpper.card_delete_cycle H c hc
        have hlen : 3 ≤ c.length := hc.three_le_length
        have hlt : R.edgeSet.ncard < m := by omega
        have heR : EvenGraph R := even_delete_cycle H heH c hc
        obtain ⟨D, hg, hd, hD⟩ := ih R.edgeSet.ncard hlt R rfl heR
        obtain ⟨D', hg', hd', hD'⟩ := add_cycle_to_cycle_decomposition H c hc D hg hd
        refine ⟨D', hg', hd', ?_⟩
        omega
  obtain ⟨D, hg, hd, hD⟩ := aux G.edgeSet.ncard G rfl he
  refine ⟨D, hg, hd, ?_⟩
  simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using hD

/-- A connected 2-regular simple graph cannot have only one edge. -/
theorem single_edge_not_cycle {V : Type u} [Fintype V] (G : SimpleGraph V)
    (he : G.edgeFinset.card = 1) : ¬ IsCycleGraph G := by
  intro h
  have hm := Independent.two_regular_edge_count G h.2
  have hn := CounterexampleAnalysis.connected_two_regular_card G h.1 h.2
  omega

/-- Lifting subgraphs to a supergraph on the same vertex type is injective. -/
theorem liftPiece_injective {V : Type u} {R G : SimpleGraph V} (h : R ≤ G) :
    Function.Injective (liftPiece h) := by
  intro K L hKL
  apply Subgraph.ext
  · have hh := congrArg (fun X : G.Subgraph ↦ X.verts) hKL
    exact hh
  · have hh := congrArg (fun X : G.Subgraph ↦ X.Adj) hKL
    exact hh

/-- Each canonical edge piece has exactly one edge. -/
theorem edgePieces_each_one_edge {V : Type u} [Fintype V] (G : SimpleGraph V)
    (K : G.Subgraph) (hK : K ∈ CounterexampleAnalysis.edgePieces G) :
    K.coe.edgeFinset.card = 1 := by
  classical
  change K ∈ Finset.univ.image (CounterexampleAnalysis.edgePiece G) at hK
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hK
  rw [CounterexampleAnalysis.coe_edge_count G, CounterexampleAnalysis.edgePiece_edgeSet]
  simp

/-- Every finite graph has an exact cycle/edge decomposition whose singleton
edges form a forest with at most `n-1` edges.  The singleton edges are exactly
the edges of that forest; deleting them leaves an even graph.  Moreover, if
`m` is the total number of edges and `s` the number of singleton pieces, then
the total number `q` of pieces satisfies `3*q ≤ m + 2*s`. -/
theorem forest_singletons_decomposition {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ (F : SimpleGraph V) (D : Finset G.Subgraph),
      F ≤ G ∧ F.IsAcyclic ∧ EvenGraph (G \ F) ∧
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (∀ K ∈ D.filter (fun K ↦ ¬ IsCycleGraph K.coe), K.edgeSet.ncard = 1) ∧
      (⋃ K ∈ D.filter (fun K ↦ ¬ IsCycleGraph K.coe), K.edgeSet) = F.edgeSet ∧
      (D.filter (fun K ↦ ¬ IsCycleGraph K.coe)).card = F.edgeFinset.card ∧
      F.edgeFinset.card ≤ Fintype.card V - 1 ∧
      3 * D.card ≤ G.edgeFinset.card + 2 * F.edgeFinset.card := by
  classical
  obtain ⟨F, hFG, hFa, hFc, hFe⟩ := exists_forest_even_complement_sharp G
  let E : SimpleGraph V := G \ F
  have hEG : E ≤ G := sdiff_le
  have hEF : Disjoint E F := disjoint_sdiff_self_left
  have hcover : E ⊔ F = G := sdiff_sup_cancel hFG
  obtain ⟨DE, hDEgood, hDE, hDEcard⟩ := even_graph_cycle_decomposition E hFe
  let DF := CounterexampleAnalysis.edgePieces F
  have hDF := CounterexampleAnalysis.edgePieces_isDecomposition F
  let C : Finset G.Subgraph := DE.image (liftPiece hEG)
  let Q : Finset G.Subgraph := DF.image (liftPiece hFG)
  have hmerge := merge_disjoint_decompositions hEG hFG hEF hcover DE DF hDE hDF
  have hCgood : ∀ K ∈ C, IsCycleGraph K.coe := by
    intro K hK
    obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
    change IsCycleGraph K₀.coe
    exact hDEgood K₀ hK₀
  have hQnot : ∀ K ∈ Q, ¬ IsCycleGraph K.coe := by
    intro K hK
    obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
    change ¬ IsCycleGraph K₀.coe
    exact single_edge_not_cycle K₀.coe (edgePieces_each_one_edge F K₀ hK₀)
  have hfilter : (C ∪ Q).filter (fun K ↦ ¬ IsCycleGraph K.coe) = Q := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨(hK | hK), hnot⟩
      · exact (hnot (hCgood K hK)).elim
      · exact hK
    · intro hK
      exact ⟨Or.inr hK, hQnot K hK⟩
  have hQcard : Q.card = F.edgeFinset.card := by
    calc
      Q.card = DF.card := Finset.card_image_of_injective DF (liftPiece_injective hFG)
      _ = F.edgeFinset.card := CounterexampleAnalysis.edgePieces_card F
  have hm : G.edgeFinset.card = E.edgeFinset.card + F.edgeFinset.card := by
    have hh := Set.ncard_union_eq (disjoint_edgeSet.mpr hEF) (Set.toFinite _) (Set.toFinite _)
    rw [← edgeSet_sup, hcover] at hh
    simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using hh
  refine ⟨F, C ∪ Q, hFG, hFa, hFe, ?_, hmerge.1, ?_, ?_, ?_, hFc, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact Or.inl (hCgood K hK)
    · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      change IsCycleOrEdge K₀.coe
      exact CounterexampleAnalysis.edgePieces_are_edges F K₀ hK₀
  · intro K hK
    rw [hfilter] at hK
    obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
    rw [liftPiece_edgeSet, Independent.subgraph_edge_count F K₀]
    simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using
      edgePieces_each_one_edge F K₀ hK₀
  · rw [hfilter, liftPieces_edge_union hFG DF, hDF.2]
  · rw [hfilter, hQcard]
  · have hsize : (C ∪ Q).card ≤ DE.card + F.edgeFinset.card := by
      calc
        _ ≤ DE.card + DF.card := hmerge.2
        _ = DE.card + F.edgeFinset.card := by rw [CounterexampleAnalysis.edgePieces_card]
    simp only [GreedyUpper.edgeFinset_card_eq_ncard] at hsize hDEcard hm ⊢
    omega

/-- In particular, a graph on `n` vertices and `m` edges has a cycle/edge
decomposition with at most `n-1` singleton pieces and at most
`(m + 2*(n-1))/3` total pieces. -/
theorem all_graphs_few_singletons {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
      (D.filter (fun K ↦ ¬ IsCycleGraph K.coe)).card ≤ Fintype.card V - 1 ∧
      3 * D.card ≤ G.edgeFinset.card + 2 * (Fintype.card V - 1) := by
  obtain ⟨F, D, hFG, hFa, hFe, hg, hd, hsingle, hunion, hcard, hF, hsize⟩ :=
    forest_singletons_decomposition G
  refine ⟨D, hg, hd, ?_, ?_⟩
  · rw [hcard]
    exact hF
  · omega

/-- The spanning graph formed from all edges of a finite subgraph family. -/
noncomputable def pieceGraph {V : Type u} (G : SimpleGraph V)
    (D : Finset G.Subgraph) : SimpleGraph V :=
  ⨆ K ∈ D, K.spanningCoe

@[simp] theorem pieceGraph_edgeSet {V : Type u} (G : SimpleGraph V)
    (D : Finset G.Subgraph) :
    (pieceGraph G D).edgeSet = ⋃ K ∈ D, K.edgeSet := by
  simp only [pieceGraph, edgeSet_iSup, Subgraph.edgeSet_spanningCoe]

@[simp] theorem pieceGraph_empty {V : Type u} (G : SimpleGraph V) :
    pieceGraph G ∅ = ⊥ := by
  apply edgeSet_injective
  simp

@[simp] theorem pieceGraph_insert {V : Type u} (G : SimpleGraph V)
    (K : G.Subgraph) (D : Finset G.Subgraph) :
    pieceGraph G (insert K D) = K.spanningCoe ⊔ pieceGraph G D := by
  classical
  apply edgeSet_injective
  ext e
  simp only [pieceGraph_edgeSet, edgeSet_sup, Subgraph.edgeSet_spanningCoe,
    Set.mem_iUnion, Finset.mem_insert, Set.mem_union]
  constructor
  · rintro ⟨L, rfl | hL, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨L, hL, he⟩
  · rintro (he | ⟨L, hL, he⟩)
    · exact ⟨K, Or.inl rfl, he⟩
    · exact ⟨L, Or.inr hL, he⟩

/-- The graph of a family of subgraphs is contained in the ambient graph. -/
theorem pieceGraph_le {V : Type u} (G : SimpleGraph V) (D : Finset G.Subgraph) :
    pieceGraph G D ≤ G := by
  apply iSup_le
  intro K
  apply iSup_le
  intro hK
  exact K.spanningCoe_le

/-- An intrinsic cycle piece has even degree at every ambient vertex, with
zero degree outside its vertex set. -/
theorem cycle_piece_spanning_even {V : Type u} [Fintype V] (G : SimpleGraph V)
    (K : G.Subgraph) (hK : IsCycleGraph K.coe) : EvenGraph K.spanningCoe := by
  let hl : K.coe.LocallyFinite := fun x ↦
    @Subtype.fintype K.verts (fun w ↦ w ∈ K.coe.neighborSet x)
      (fun _ ↦ Classical.propDecidable _) inferInstance
  have hr : @IsRegularOfDegree _ K.coe hl 2 := hK.2
  intro x
  have h := @Independent.cycle_piece_even_incidence V _ G K hl hr x
  have hi : (K.incidenceSet x).ncard = K.spanningCoe.degree x := by
    have hset : K.incidenceSet x = K.spanningCoe.incidenceSet x := rfl
    rw [hset, Set.ncard_eq_toFinset_card', Set.toFinset_card, card_incidenceSet_eq_degree]
  rwa [hi] at h

/-- A finite edge-disjoint union of cycle pieces is even. -/
theorem pieceGraph_even_of_cycles {V : Type u} [Fintype V] (G : SimpleGraph V)
    (D : Finset G.Subgraph)
    (hdisj : (D : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet))
    (hgood : ∀ K ∈ D, IsCycleGraph K.coe) : EvenGraph (pieceGraph G D) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    rw [pieceGraph_empty]
    intro x
    simp [SimpleGraph.degree]
  | @insert K D hKD ih =>
    have hDdisj : (D : Set G.Subgraph).PairwiseDisjoint (fun L ↦ L.edgeSet) := by
      intro L hL M hM hLM
      exact hdisj (Finset.mem_insert_of_mem hL) (Finset.mem_insert_of_mem hM) hLM
    have hDgood : ∀ L ∈ D, IsCycleGraph L.coe := by
      intro L hL
      exact hgood L (Finset.mem_insert_of_mem hL)
    have hcross : Disjoint K.spanningCoe (pieceGraph G D) := by
      rw [← disjoint_edgeSet]
      apply Set.disjoint_left.mpr
      intro e heK heD
      have heK' : e ∈ K.edgeSet := by simpa using heK
      rw [pieceGraph_edgeSet] at heD
      simp only [Set.mem_iUnion] at heD
      obtain ⟨L, hL, heL⟩ := heD
      have hKL : K ≠ L := fun h ↦ hKD (h ▸ hL)
      exact Set.disjoint_left.mp (hdisj (Finset.mem_insert_self K D)
        (Finset.mem_insert_of_mem hL) hKL) heK' heL
    rw [pieceGraph_insert]
    exact even_sup_of_disjoint hcross
      (cycle_piece_spanning_even G K (hgood K (Finset.mem_insert_self K D)))
      (ih hDdisj hDgood)

/-- Disjoint subfamilies of an edge-disjoint family span disjoint graphs. -/
theorem pieceGraphs_disjoint {V : Type u} (G : SimpleGraph V)
    (D A B : Finset G.Subgraph)
    (hd : (D : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet))
    (hA : A ⊆ D) (hB : B ⊆ D) (hab : Disjoint A B) :
    Disjoint (pieceGraph G A) (pieceGraph G B) := by
  classical
  rw [← disjoint_edgeSet]
  apply Set.disjoint_left.mpr
  intro e heA heB
  rw [pieceGraph_edgeSet] at heA heB
  simp only [Set.mem_iUnion] at heA heB
  obtain ⟨K, hK, heK⟩ := heA
  obtain ⟨L, hL, heL⟩ := heB
  have hKL : K ≠ L := fun eq ↦ (Finset.disjoint_left.mp hab hK) (eq ▸ hL)
  exact Set.disjoint_left.mp (hd (hA hK) (hB hL) hKL) heK heL

/-- Splitting an edge-disjoint family into disjoint subfamilies splits its
spanning graph into edge-disjoint graphs. -/
theorem pieceGraph_union {V : Type u} (G : SimpleGraph V)
    (A B : Finset G.Subgraph) :
    pieceGraph G (A ∪ B) = pieceGraph G A ⊔ pieceGraph G B := by
  classical
  apply edgeSet_injective
  ext e
  simp only [pieceGraph_edgeSet, edgeSet_sup, Set.mem_iUnion,
    Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨K, (hKA | hKB), he⟩
    · exact Or.inl ⟨K, hKA, he⟩
    · exact Or.inr ⟨K, hKB, he⟩
  · rintro (⟨K, hK, he⟩ | ⟨K, hK, he⟩)
    · exact ⟨K, Or.inl hK, he⟩
    · exact ⟨K, Or.inr hK, he⟩

/-- A decomposition spans precisely the original graph. -/
theorem pieceGraph_of_decomposition {V : Type u} (G : SimpleGraph V)
    (D : Finset G.Subgraph) (hd : IsDecomposition G D) : pieceGraph G D = G := by
  apply edgeSet_injective
  rw [pieceGraph_edgeSet, hd.2]

/-- On an even graph, one can retain every cycle piece in any given
cycle/edge decomposition, and replace its singleton-edge pieces by cycles.
The new cycles use at least three of the old singleton edges each. -/
theorem even_mixed_decomposition_to_cycles_quantitative {V : Type u} [Fintype V]
    (G : SimpleGraph V) (he : EvenGraph G) (D : Finset G.Subgraph)
    (hg : ∀ K ∈ D, IsCycleOrEdge K.coe) (hd : IsDecomposition G D) :
    ∃ D' : Finset G.Subgraph,
      (D.filter fun K ↦ IsCycleGraph K.coe) ⊆ D' ∧
      (∀ K ∈ D', IsCycleGraph K.coe) ∧ IsDecomposition G D' ∧
      D'.card ≤ (D.filter fun K ↦ IsCycleGraph K.coe).card +
        (D.filter fun K ↦ ¬IsCycleGraph K.coe).card / 3 := by
  classical
  let P : G.Subgraph → Prop := fun K ↦ IsCycleGraph K.coe
  let C : Finset G.Subgraph := D.filter P
  let S : Finset G.Subgraph := D.filter fun K ↦ ¬P K
  let E : SimpleGraph V := pieceGraph G C
  let F : SimpleGraph V := pieceGraph G S
  have hCsub : C ⊆ D := Finset.filter_subset _ _
  have hSsub : S ⊆ D := Finset.filter_subset _ _
  have hCS : Disjoint C S := by
    apply Finset.disjoint_left.mpr
    intro K hKC hKS
    exact (Finset.mem_filter.mp hKS).2 (Finset.mem_filter.mp hKC).2
  have hCD : (C : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) := by
    intro K hK L hL hKL
    exact hd.1 (hCsub hK) (hCsub hL) hKL
  have hCgood : ∀ K ∈ C, IsCycleGraph K.coe := by
    intro K hK
    exact (Finset.mem_filter.mp hK).2
  have hEeven : EvenGraph E := pieceGraph_even_of_cycles G C hCD hCgood
  have hEG : E ≤ G := pieceGraph_le G C
  have hFG : F ≤ G := pieceGraph_le G S
  have hEF : Disjoint E F := pieceGraphs_disjoint G D C S hd.1 hCsub hSsub hCS
  have hCSunion : C ∪ S = D := by
    ext K
    simp only [C, S, Finset.mem_union, Finset.mem_filter]
    by_cases hp : P K <;> simp [hp]
  have hcover : E ⊔ F = G := by
    change pieceGraph G C ⊔ pieceGraph G S = G
    rw [← pieceGraph_union, hCSunion, pieceGraph_of_decomposition G D hd]
  have hFEq : G \ E = F := by
    have hcross : ∀ a b, E.Adj a b → ¬ F.Adj a b := by
      intro a b ha hb
      exact Set.disjoint_left.mp (disjoint_edgeSet.mpr hEF)
        (E.mem_edgeSet.mpr ha) (F.mem_edgeSet.mpr hb)
    ext a b
    simp only [sdiff_adj, ← hcover, sup_adj]
    have hh := hcross a b
    tauto
  have hFeven : EvenGraph F := by
    have hh := even_sdiff hEG he hEeven
    rwa [hFEq] at hh
  have hsingle : ∀ K ∈ S, K.edgeSet.ncard = 1 := by
    intro K hK
    have hKD := hSsub hK
    have hn : ¬IsCycleGraph K.coe := (Finset.mem_filter.mp hK).2
    have hone : K.coe.edgeFinset.card = 1 := (hg K hKD).resolve_left hn
    rw [Independent.subgraph_edge_count G K]
    simpa only [GreedyUpper.edgeFinset_card_eq_ncard] using hone
  have hFcard : F.edgeFinset.card ≤ S.card := by
    rw [GreedyUpper.edgeFinset_card_eq_ncard]
    change (pieceGraph G S).edgeSet.ncard ≤ S.card
    rw [pieceGraph_edgeSet]
    calc
      _ ≤ ∑ K ∈ S, K.edgeSet.ncard := S.set_ncard_biUnion_le (fun K ↦ K.edgeSet)
      _ = ∑ _K ∈ S, (1 : ℕ) := Finset.sum_congr rfl hsingle
      _ = S.card := by simp
  obtain ⟨DF, hDFgood, hDF, hDFcard⟩ := even_graph_cycle_decomposition F hFeven
  have hDFsmall : DF.card ≤ S.card / 3 := by omega
  let Q : Finset G.Subgraph := DF.image (liftPiece hFG)
  have hQdisj : (Q : Set G.Subgraph).PairwiseDisjoint (fun K ↦ K.edgeSet) :=
    liftPieces_pairwise hFG DF hDF
  have hCQ : ∀ K ∈ C, ∀ L ∈ Q, Disjoint K.edgeSet L.edgeSet := by
    intro K hK L hL
    have hKE : K.edgeSet ⊆ E.edgeSet := by
      intro e heK
      change e ∈ (pieceGraph G C).edgeSet
      rw [pieceGraph_edgeSet]
      simp only [Set.mem_iUnion]
      exact ⟨K, hK, heK⟩
    exact (disjoint_edgeSet.mpr hEF).mono hKE (liftPieces_edge_subset hFG DF L hL)
  refine ⟨C ∪ Q, Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with hK | hK
    · exact hCgood K hK
    · obtain ⟨K₀, hK₀, rfl⟩ := Finset.mem_image.mp hK
      change IsCycleGraph K₀.coe
      exact hDFgood K₀ hK₀
  · constructor
    · intro K hK L hL hKL
      rcases Finset.mem_union.mp hK with hK | hK <;>
        rcases Finset.mem_union.mp hL with hL | hL
      · exact hCD hK hL hKL
      · exact hCQ K hK L hL
      · exact (hCQ L hL K hK).symm
      · exact hQdisj hK hL hKL
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_union]
      constructor
      · rintro ⟨K, _, heK⟩
        exact K.edgeSet_subset heK
      · intro heG
        have heEF : e ∈ E.edgeSet ∪ F.edgeSet := by
          rw [← edgeSet_sup, hcover]
          exact heG
        rcases heEF with heE | heF
        · change e ∈ (pieceGraph G C).edgeSet at heE
          rw [pieceGraph_edgeSet] at heE
          simp only [Set.mem_iUnion] at heE
          obtain ⟨K, hK, heK⟩ := heE
          exact ⟨K, Or.inl hK, heK⟩
        · have heQ : e ∈ ⋃ K ∈ Q, K.edgeSet := by
            rw [liftPieces_edge_union hFG DF, hDF.2]
            exact heF
          simp only [Set.mem_iUnion] at heQ
          obtain ⟨K, hK, heK⟩ := heQ
          exact ⟨K, Or.inr hK, heK⟩
  · calc
      (C ∪ Q).card ≤ C.card + Q.card := Finset.card_union_le _ _
      _ ≤ C.card + S.card / 3 := Nat.add_le_add_left (Finset.card_image_le.trans hDFsmall) _

/-- In particular, converting an even-graph decomposition to cycles never
increases the number of pieces. -/
theorem even_mixed_decomposition_to_cycles {V : Type u} [Fintype V]
    (G : SimpleGraph V) (he : EvenGraph G) (D : Finset G.Subgraph)
    (hg : ∀ K ∈ D, IsCycleOrEdge K.coe) (hd : IsDecomposition G D) :
    ∃ D' : Finset G.Subgraph,
      (∀ K ∈ D', IsCycleGraph K.coe) ∧ IsDecomposition G D' ∧ D'.card ≤ D.card := by
  classical
  obtain ⟨D', hkeep, hg', hd', hcard⟩ :=
    even_mixed_decomposition_to_cycles_quantitative G he D hg hd
  refine ⟨D', hg', hd', ?_⟩
  have hpartition := Finset.card_filter_add_card_filter_not (s := D)
    (fun K ↦ IsCycleGraph K.coe)
  have hdiv : (D.filter fun K ↦ ¬IsCycleGraph K.coe).card / 3 ≤
      (D.filter fun K ↦ ¬IsCycleGraph K.coe).card := Nat.div_le_self _ _
  omega

/-- At a fixed constant, a mixed decomposition bound for even graphs gives
cycle-only decompositions with the same constant. -/
theorem even_mixed_bound_to_cycle_bound {C : ℝ}
    (h : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleGraph K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ) := by
  intro V _ _ G he
  obtain ⟨D, hg, hd, hb⟩ := h G he
  obtain ⟨D', hg', hd', hc⟩ := even_mixed_decomposition_to_cycles G he D hg hd
  refine ⟨D', hg', hd', ?_⟩
  have hc' : (D'.card : ℝ) ≤ D.card := by exact_mod_cast hc
  exact hc'.trans hb

/-- Quantitatively, the cycle-only bound `C*n` on even graphs yields
`C*n + (n-1)` on arbitrary graphs, with natural-number subtraction. -/
theorem even_cycle_bound_implies_all_sharp {C : ℝ}
    (h : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleGraph K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ) +
          ((Fintype.card V - 1 : ℕ) : ℝ) := by
  intro V _ _ G
  obtain ⟨E, F, hEG, hFG, he, hFa, hFc, hdisj, hcover, hcombine⟩ :=
    reduce_to_even_graph G
  obtain ⟨D, hg, hd, hb⟩ := h E he
  have hgood : ∀ K ∈ D, IsCycleOrEdge K.coe := fun K hK ↦ Or.inl (hg K hK)
  obtain ⟨D', hg', hd', hs⟩ := hcombine D hgood hd
  refine ⟨D', hg', hd', ?_⟩
  have hs' : D'.card ≤ D.card + (Fintype.card V - 1) :=
    hs.trans (Nat.add_le_add_left hFc _)
  have hsR : (D'.card : ℝ) ≤ (D.card : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast hs'
  calc
    _ ≤ (D.card : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := hsR
    _ ≤ C * (Fintype.card V : ℝ) + ((Fintype.card V - 1 : ℕ) : ℝ) := by linarith [hb]

/-- A cycle-only `C*n` bound for even graphs yields a mixed `(C+1)*n` bound
for all finite graphs. -/
theorem even_cycle_bound_implies_all {C : ℝ}
    (h : ∀ {V : Type u} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleGraph K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, IsCycleOrEdge K.coe) ∧ IsDecomposition G D ∧
        (D.card : ℝ) ≤ (C + 1) * (Fintype.card V : ℝ) := by
  apply even_mixed_bound_implies_all
  intro V _ _ G he
  obtain ⟨D, hg, hd, hb⟩ := h G he
  refine ⟨D, ?_, hd, hb⟩
  intro K hK
  exact Or.inl (hg K hK)

/-- The cycle-only and cycle/edge linear bounds on even graphs are equivalent,
with no change to the linear constant. -/
theorem even_mixed_iff_even_cycles :
    UniformEvenMixedBound.{u} ↔ UniformEvenCycleBound.{u} := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, even_mixed_bound_to_cycle_bound h⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro V _ _ G he
    obtain ⟨D, hg, hd, hb⟩ := h G he
    exact ⟨D, fun K hK ↦ Or.inl (hg K hK), hd, hb⟩

/-- **Conditional equivalence, not a proof of the conjecture.** The exact
Erdős 184 proposition is equivalent to one uniform `O(n)` cycle-only
edge-decomposition bound for all finite even-degree graphs.  A constant `C`
for the even case yields `C+1` for arbitrary graphs; the reverse direction
preserves the constant after passing to a uniform linear bound. -/
theorem erdos_184_iff_even_cycles :
    (type_of% @Erdos184.erdos_184.{u}) ↔ UniformEvenCycleBound.{u} :=
  erdos_184_iff_even_mixed.trans even_mixed_iff_even_cycles

/-- The same uniform even-graph hypothesis, using explicit ordinary simple
cycle walks as pieces. -/
def UniformEvenCycleWalkBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V), EvenGraph G →
      ∃ D : Finset G.Subgraph,
        (∀ K ∈ D, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.toSubgraph = K) ∧
        IsDecomposition G D ∧
        (D.card : ℝ) ≤ C * (Fintype.card V : ℝ)

/-- Intrinsic cycle pieces and explicit simple-cycle walks have the same
uniform linear bound, with the same constant. -/
theorem even_cycles_iff_even_cycle_walks :
    UniformEvenCycleBound.{u} ↔ UniformEvenCycleWalkBound.{u} := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro V _ _ G he
    obtain ⟨D, hg, hd, hb⟩ := h G he
    exact ⟨D, fun K hK ↦ (cycle_piece_iff_walk G K).mp (hg K hK), hd, hb⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    intro V _ _ G he
    obtain ⟨D, hg, hd, hb⟩ := h G he
    exact ⟨D, fun K hK ↦ (cycle_piece_iff_walk G K).mpr (hg K hK), hd, hb⟩

/-- A formulation of the same conditional equivalence using explicit simple
cycle walks: the right-hand hypothesis is not established here. -/
theorem erdos_184_iff_even_cycle_walks :
    (type_of% @Erdos184.erdos_184.{u}) ↔ UniformEvenCycleWalkBound.{u} :=
  erdos_184_iff_even_cycles.trans even_cycles_iff_even_cycle_walks

#print axioms evenGraph_iff_even_degrees
#print axioms isCycleGraph_iff_connected_regular
#print axioms degree_sup_of_disjoint
#print axioms degree_sdiff_add
#print axioms cycle_spanning_even
#print axioms cycle_piece_iff_walk
#print axioms even_acyclic_eq_bot
#print axioms acyclic_edge_bound_sub_one
#print axioms exists_forest_even_complement
#print axioms exists_forest_even_complement_sharp
#print axioms delete_at_most_card_vertices_to_even
#print axioms delete_at_most_card_vertices_sub_one_to_even
#print axioms reduce_to_even_graph
#print axioms even_graph_cycle_decomposition
#print axioms forest_singletons_decomposition
#print axioms all_graphs_few_singletons
#print axioms even_mixed_decomposition_to_cycles_quantitative
#print axioms even_mixed_decomposition_to_cycles
#print axioms even_mixed_bound_to_cycle_bound
#print axioms even_cycle_bound_implies_all_sharp
#print axioms even_cycle_bound_implies_all
#print axioms erdos_184_iff_even_mixed
#print axioms even_mixed_iff_even_cycles
#print axioms erdos_184_iff_even_cycles
#print axioms erdos_184_iff_even_cycle_walks

end Erdos184.EvenReduction
