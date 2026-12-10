import Submission.Basic

/-! Realization of `EG.Pay` certificates as edge decompositions by subgraphs. -/

namespace EG
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A piece is specified in terms of its ambient walk or ambient edge, independently of
how edges and neighbors of the coerced graph are enumerated. -/
private def BridgePiece (H : G.Subgraph) : Prop :=
  (∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ H = p.toSubgraph) ∨
    ∃ e : Sym2 V, H.edgeSet = {e}

private theorem single_piece (e : Sym2 V) (h : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, BridgePiece H ∧ H.edgeSet = {e} := by
  induction e using Sym2.ind with
  | h a b =>
    exact ⟨G.subgraphOfAdj h, Or.inr ⟨_, edgeSet_subgraphOfAdj h⟩, edgeSet_subgraphOfAdj h⟩

/-- Build a walk with precisely the listed support and consecutive edges.
The separate endpoints give the recursive walks their correct endpoint types. -/
private theorem walk_of_links [DecidableEq V] (a b : V) (l : List V)
    (h : (ed ((a :: l) ++ [b]) : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ p : G.Walk a b, p.support = (a :: l) ++ [b] ∧ p.edges = links ((a :: l) ++ [b]) := by
  induction l generalizing a with
  | nil =>
    have hab : G.Adj a b := h (show s(a,b) ∈ ed ((a :: []) ++ [b]) by simp [ed, links])
    exact ⟨hab.toWalk, rfl, rfl⟩
  | cons c l ih =>
    have head : G.Adj a c := h (show s(a,c) ∈ ed ((a :: c :: l) ++ [b]) by simp [ed, links])
    have tail : (ed ((c :: l) ++ [b]) : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      apply h
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp he))
    obtain ⟨p, hs, he⟩ := ih c tail
    exact ⟨p.cons head, by simp only [Walk.support_cons, hs, List.cons_append],
      by simp only [Walk.edges_cons, he, List.cons_append, links]⟩

private theorem circuit_piece [DecidableEq V] {E : Ed V} (hc : Circuit E)
    (h : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ H : G.Subgraph, BridgePiece H ∧ H.edgeSet = E := by
  obtain ⟨a, l, hn, hl, rfl⟩ := hc
  obtain ⟨p, hs, he⟩ := walk_of_links a a l h
  have hlen : 3 ≤ p.length := by
    have hcount := p.length_support
    simp [hs] at hcount
    omega
  have hcy : p.IsCycle := by
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hlen⟩
    rw [p.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
    exact List.nodup_append_comm.mpr (show ([a] ++ l).Nodup from hn)
  refine ⟨p.toSubgraph, Or.inl ⟨a, p, hcy, rfl⟩, ?_⟩
  ext e
  simp only [p.mem_edges_toSubgraph, he, Finset.mem_coe, ed, List.mem_toFinset]

private theorem coe_edge_count (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

private theorem BridgePiece.shape [Fintype V] {H : G.Subgraph} (h : BridgePiece H)
    {i : H.coe.LocallyFinite} {j : Fintype H.coe.edgeSet} :
    (H.coe.Connected ∧ @IsRegularOfDegree _ H.coe i 2) ∨ (@edgeFinset _ H.coe j).card = 1 := by
  classical
  rcases h with ⟨v, p, hp, rfl⟩ | ⟨e, he⟩
  · refine Or.inl ⟨p.toSubgraph_connected.coe, fun x => ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp x.2)
  · right
    rw [coe_edge_count, he, Set.ncard_singleton]

/-- For the induction on `Pay`, cover only the certified subset, but use subgraphs
of the *same* ambient graph throughout. -/
private structure PieceCover (E : Ed V) (D : Finset G.Subgraph) : Prop where
  piece : ∀ H ∈ D, BridgePiece H
  disjoint : (D : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet
  cover : (⋃ H ∈ (D : Set G.Subgraph), H.edgeSet) = E

private theorem PieceCover.single {E : Ed V} {H : G.Subgraph} (h : BridgePiece H)
    (he : H.edgeSet = E) : PieceCover E {H} := by
  exact ⟨by simpa using h, by simp, by simpa using he⟩

private theorem PieceCover.edge_subset {E : Ed V} {D : Finset G.Subgraph} (c : PieceCover E D)
    {H : G.Subgraph} (hH : H ∈ D) : H.edgeSet ⊆ E := by
  rw [← c.cover]
  exact fun _ he => Set.mem_iUnion₂.mpr ⟨H, hH, he⟩

private theorem PieceCover.union [DecidableEq V] [DecidableEq G.Subgraph]
    {E F : Ed V} {D D' : Finset G.Subgraph}
    (c : PieceCover E D) (d : PieceCover F D') (hd : Disjoint E F) :
    PieceCover (E ∪ F) (D ∪ D') := by
  constructor
  · intro H hH
    exact (Finset.mem_union.mp hH).elim (c.piece H) (d.piece H)
  · rw [Finset.coe_union]
    apply c.disjoint.union d.disjoint
    intro H hH K hK _
    exact (Finset.disjoint_coe.mpr hd).mono (c.edge_subset hH) (d.edge_subset hK)
  · simp only [Finset.coe_union, Set.biUnion_union, c.cover, d.cover]

private theorem cover_of_pay [DecidableEq V] {E : Ed V} {k : ℕ} (hp : Pay E k)
    (hEG : (E : Set (Sym2 V)) ⊆ G.edgeSet) :
    ∃ D : Finset G.Subgraph, PieceCover E D ∧ D.card ≤ k := by
  classical
  induction hp with
  | empty => exact ⟨∅, ⟨by simp, by simp, by simp⟩, by simp⟩
  | one e =>
    obtain ⟨H, hH, he⟩ := single_piece e (hEG (Finset.mem_singleton_self e))
    exact ⟨{H}, PieceCover.single hH (by simpa using he), by simp⟩
  | cycle hc =>
    obtain ⟨H, hH, he⟩ := circuit_piece hc hEG
    exact ⟨{H}, PieceCover.single hH he, by simp⟩
  | add _ _ sep ih₁ ih₂ =>
    obtain ⟨D, c, hD⟩ := ih₁ (fun _ he => hEG (Finset.mem_union_left _ he))
    obtain ⟨D', d, hD'⟩ := ih₂ (fun _ he => hEG (Finset.mem_union_right _ he))
    exact ⟨D ∪ D', c.union d sep, (Finset.card_union_le _ _).trans (Nat.add_le_add hD hD')⟩
  | mono _ hab ih =>
    obtain ⟨D, c, hD⟩ := ih hEG
    exact ⟨D, c, hD.trans hab⟩

/-- Realize a payment on the entire graph. The piece condition holds for *any*
finite enumerations of the neighbors and edges of `H.coe`, including ones chosen
when defining a predicate on a generic finite graph rather than a subgraph. -/
theorem Pay.toDecompositionWithInstances [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {k : ℕ} (hp : Pay G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∀ {i : H.coe.LocallyFinite} {j : Fintype H.coe.edgeSet},
        (H.coe.Connected ∧ @IsRegularOfDegree _ H.coe i 2) ∨ (@edgeFinset _ H.coe j).card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, c, hcard⟩ := cover_of_pay hp G.coe_edgeFinset.le
  refine ⟨D, ?_, ⟨c.disjoint, c.cover.trans G.coe_edgeFinset⟩, hcard⟩
  intro H hH i j
  exact (c.piece H hH).shape

open scoped Classical in
/-- A payment for `G.edgeFinset` gives an actual edge-disjoint decomposition into
connected 2-regular subgraphs and single edges, with at most the paid number of pieces. -/
theorem Pay.toDecomposition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {k : ℕ} (hp : Pay G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨D, hD, hd, hk⟩ := hp.toDecompositionWithInstances G
  exact ⟨D, fun H hH => hD H hH, hd, hk⟩

end EG
