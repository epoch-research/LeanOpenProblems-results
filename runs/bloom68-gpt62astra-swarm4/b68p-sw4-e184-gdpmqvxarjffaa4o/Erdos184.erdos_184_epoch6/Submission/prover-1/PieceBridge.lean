import Submission.Piece

/-!
# Even remainders and the bridge from pieces to subgraphs

We may peel at most one edge per vertex (in total) to leave even degrees. A list of
edge-disjoint pieces covering the graph gives a decomposition in the subgraph formulation.
-/

namespace EG184

open SimpleGraph
open scoped Classical

variable {V : Type*}

/-- The edges represented by a piece are edges of the ambient graph. -/
theorem Piece.edges_subset_edgeFinset [Fintype V] {G : SimpleGraph V} (p : Piece G) :
    p.edges ⊆ G.edgeFinset := by
  cases p with
  | single h => simpa using h
  | cycle w hw =>
    intro e he
    exact mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp he))

/-- The union of the edges of any list of pieces lies in the ambient graph. -/
theorem covered_subset_edgeFinset [Fintype V] {G : SimpleGraph V} (L : List (Piece G)) :
    covered L ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨p, _, hp⟩ := mem_covered.mp he
  exact p.edges_subset_edgeFinset hp

/-- Every edge subset has an exact packing by one single-edge piece for each edge. -/
theorem exists_singles_pack [Fintype V] (G : SimpleGraph V) (S : Finset (Sym2 V))
    (hS : S ⊆ G.edgeFinset) :
    ∃ L : List (Piece G), IsPack L ∧ covered L = S ∧ L.length = S.card ∧
      ∀ p ∈ L, ∃ (u v : V) (h : G.Adj u v), p = Piece.single h := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | insert e S he ih =>
    obtain ⟨L, hp, hc, hn, hs⟩ := ih ((Finset.subset_insert _ _).trans hS)
    obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
    have ha : G.Adj u v := mem_edgeFinset.mp (hS (Finset.mem_insert_self ..))
    refine ⟨Piece.single ha :: L, isPack_cons.mpr ⟨?_, hp⟩, ?_, ?_, ?_⟩
    · simpa [hc] using he
    · simp [hc]
    · simpa [hn] using (Finset.card_insert_of_notMem he).symm
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨u, v, ha, rfl⟩
      · exact hs q hq

private theorem even_degree_of_isCycles [Fintype V] {C : SimpleGraph V}
    (hC : C.IsCycles) (v : V) : Even (C.degree v) := by
  rw [degree, neighborFinset, ← Set.ncard_eq_toFinset_card']
  by_cases hv : (C.neighborSet v).Nonempty
  · rw [hC hv]
    decide
  · simp [Set.not_nonempty_iff_eq_empty.mp hv]

/-- Extend the forest to a tree on the same vertices to bound its number of edges. -/
private theorem forest_card_le [Fintype V] {F : SimpleGraph V} [Fintype F.edgeSet] (hF : F.IsAcyclic) :
    F.edgeFinset.card ≤ Fintype.card V := by
  rcases isEmpty_or_nonempty V with h | h
  · have he : F.edgeFinset = ∅ := Subsingleton.elim _ _
    simp [he]
  · obtain ⟨T, hFT, hT⟩ := Finite.exists_le_maximal hF
    have ht := (maximal_isAcyclic_iff_isTree.mp hT).card_edgeFinset
    have hf := Finset.card_le_card (edgeFinset_mono hFT)
    omega

/-- Some spanning subgraph has even degrees and omits at most as many edges as vertices.
In fact, for an inclusion-maximal even subgraph the omitted edges form a forest. -/
theorem exists_even_remainder_of_decidableEq [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, Even (H.degree v)) ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V := by
  let P (H : SimpleGraph V) := H ≤ G ∧ ∀ v, Even (H.degree v)
  have hbot : P ⊥ := ⟨bot_le, by simp [degree]⟩
  obtain ⟨H, _, hH⟩ := Finite.exists_le_maximal hbot
  have hforest : (G \ H).IsAcyclic := by
    intro u w hw
    let C := w.toSubgraph.spanningCoe
    have hC : C ≤ G \ H := w.toSubgraph.spanningCoe_le
    have hdisj : Disjoint H C := disjoint_sdiff_self_right.mono_right hC
    have hsup : P (H ⊔ C) := by
      refine ⟨sup_le hH.prop.1 (hC.trans sdiff_le), fun v ↦ ?_⟩
      simp only [degree, neighborFinset_sup]
      rw [Finset.card_union_of_disjoint (disjoint_neighborFinset_of_disjoint _ _ v hdisj)]
      exact (hH.prop.2 v).add (even_degree_of_isCycles hw.isCycles_spanningCoe_toSubgraph v)
    have hCH : C ≤ H := le_sup_right.trans (hH.le_of_ge hsup le_sup_left)
    have ha : C.Adj u w.snd := w.toSubgraph_adj_snd hw.not_nil
    exact (hC ha).2 (hCH ha)
  exact ⟨H, hH.prop.1, hH.prop.2, by simpa only [edgeFinset_sdiff] using forest_card_le hforest⟩

/-- Parity peeling with no decidable equality hypothesis on the vertex type. -/
theorem exists_even_remainder [Fintype V] (G : SimpleGraph V) :
    ∃ H : SimpleGraph V, H ≤ G ∧ (∀ v, Even (H.degree v)) ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ Fintype.card V :=
  exists_even_remainder_of_decidableEq G

/-- Realize a piece as an actual subgraph, using only the vertices of the piece. -/
def Piece.toSubgraph {G : SimpleGraph V} : Piece G → G.Subgraph
  | .single h => G.subgraphOfAdj h
  | .cycle w _ => w.toSubgraph

/-- Realization does not change the ambient edges of a piece. -/
@[simp] theorem Piece.toSubgraph_edgeSet {G : SimpleGraph V} (p : Piece G) :
    p.toSubgraph.edgeSet = (p.edges : Set (Sym2 V)) := by
  cases p with
  | single h => simp [Piece.toSubgraph]
  | cycle w hw => ext e; simp [Piece.toSubgraph]

/-- The ambient edge count agrees with the edge count on the subgraph's own vertex type. -/
private theorem coe_edgeFinset_card_eq {G : SimpleGraph V} (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map (fun x : H.verts ↦ (x : V)) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = H.edgeSet.ncard := by rw [H.image_coe_edgeSet_coe]

/-- A realized cycle is connected and 2-regular; a realized single has one edge. -/
theorem Piece.toSubgraph_shape [Fintype V] {G : SimpleGraph V} (p : Piece G) :
    (p.toSubgraph.coe.Connected ∧ p.toSubgraph.coe.IsRegularOfDegree 2) ∨
      p.toSubgraph.coe.edgeFinset.card = 1 := by
  cases p with
  | single h =>
    right
    simp only [coe_edgeFinset_card_eq, Piece.toSubgraph_edgeSet, Piece.edges_single,
      Finset.coe_singleton, Set.ncard_singleton]
  | cycle w hw =>
    left
    refine ⟨w.toSubgraph_connected.coe, fun v ↦ ?_⟩
    rw [Subgraph.coe_degree, Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hw.ncard_neighborSet_toSubgraph_eq_two (w.mem_verts_toSubgraph.mp v.property)

/-- An edge-disjoint list of pieces covering the graph yields a finite decomposition into
cycle and single-edge subgraphs with no increase in the number of parts. -/
theorem exists_decomposition_of_pack [Fintype V] {G : SimpleGraph V} (L : List (Piece G))
    (hpack : IsPack L) (hcov : covered L = G.edgeFinset) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ L.length := by
  let D := L.toFinset.image Piece.toSubgraph
  have hmem {H : G.Subgraph} : H ∈ D ↔ ∃ p ∈ L, p.toSubgraph = H := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, Finset.card_image_le.trans (List.toFinset_card_le L)⟩
  · intro H hH
    obtain ⟨p, _, rfl⟩ := hmem.mp hH
    exact p.toSubgraph_shape
  · intro H hH K hK hne
    obtain ⟨p, hp, rfl⟩ := hmem.mp hH
    obtain ⟨q, hq, rfl⟩ := hmem.mp hK
    change Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet
    simp only [Piece.toSubgraph_edgeSet, Finset.disjoint_coe]
    exact List.Pairwise.forall hpack hp hq (ne_of_apply_ne Piece.toSubgraph hne)
  · ext e
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨H, _, he⟩
      exact H.edgeSet_subset he
    · intro he
      have he' : e ∈ covered L := hcov.symm ▸ mem_edgeFinset.mpr he
      obtain ⟨p, hp, hep⟩ := mem_covered.mp he'
      exact ⟨p.toSubgraph, hmem.mpr ⟨p, hp, rfl⟩, by rwa [p.toSubgraph_edgeSet]⟩

end EG184
