import Submission.Base

/-! Realizing an edge packing by subgraphs of its ambient graph. -/

namespace EG
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [LocallyFinite G]

open scoped Classical in
private def IsPiece (H : G.Subgraph) : Prop :=
  (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1

/-- A partial decomposition covers exactly `E`. Its edge sets live on `V`,
whereas the piece condition is checked on each subgraph's own vertices. -/
private structure Realization (G : SimpleGraph V) [LocallyFinite G] (E : Finset (Sym2 V)) (k : ℕ) where
  parts : Finset G.Subgraph
  piece : ∀ H ∈ parts, IsPiece H
  edges_nonempty : ∀ H ∈ parts, H.edgeSet.Nonempty
  disjoint : (parts : Set G.Subgraph).PairwiseDisjoint Subgraph.edgeSet
  cover : (⋃ H ∈ parts, H.edgeSet) = (E : Set (Sym2 V))
  card_le : parts.card ≤ k

private theorem one_piece {E : Finset (Sym2 V)} (H : G.Subgraph) (hp : IsPiece H)
    (hn : E.Nonempty) (he : H.edgeSet = (E : Set (Sym2 V))) : Nonempty (Realization G E 1) := by
  refine ⟨⟨{H}, ?_, ?_, by simp, ?_, by simp⟩⟩
  · simpa using hp
  · simpa [he] using hn
  · rwa [set_biUnion_singleton]

open scoped Classical in
private theorem realize_edge {e : Sym2 V} (he : e ∈ G.edgeSet) :
    Nonempty (Realization G {e} 1) := by
  induction e using Sym2.ind with
  | h a b =>
    let H := G.subgraphOfAdj (G.mem_edgeSet.mp he)
    have hH : H.edgeSet = {s(a, b)} := by simp [H]
    refine one_piece H (Or.inr ?_) (singleton_nonempty _) (by simpa using hH)
    calc
      H.coe.edgeFinset.card = H.edgeSet.ncard := by
        rw [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', ← H.image_coe_edgeSet_coe,
          Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
      _ = 1 := by rw [hH, Set.ncard_singleton]

open scoped Classical in
private theorem realize_cycle {A : SimpleGraph V} {v : V} {p : A.Walk v v} (hp : p.IsCycle)
    (hin : ∀ e ∈ p.edges, e ∈ G.edgeSet) : Nonempty (Realization G p.edges.toFinset 1) := by
  let q := p.transfer G hin
  have hq : q.IsCycle := hp.transfer hin
  refine one_piece q.toSubgraph (Or.inl ⟨q.toSubgraph_connected.coe, fun w => ?_⟩) ?_ ?_
  · rw [← SimpleGraph.card_neighborSet_eq_degree,
      Fintype.card_congr (Subgraph.coeNeighborSetEquiv w)]
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using
      hq.ncard_neighborSet_toSubgraph_eq_two (q.mem_verts_toSubgraph.mp w.property)
  · exact (List.toFinset_nonempty_iff _).mpr (Walk.edges_eq_nil.not.mpr hp.not_nil)
  · ext e
    simp [q]

private theorem edge_subset {E : Finset (Sym2 V)} {k : ℕ} (r : Realization G E k)
    {H : G.Subgraph} (hH : H ∈ r.parts) : H.edgeSet ⊆ (E : Set (Sym2 V)) := by
  rw [← r.cover]
  exact subset_set_biUnion_of_mem (f := Subgraph.edgeSet) hH

open scoped Classical in
private theorem realize_union {E F : Finset (Sym2 V)} {a b : ℕ} (r : Realization G E a)
    (s : Realization G F b) (hd : Disjoint E F) : Nonempty (Realization G (E ∪ F) (a + b)) := by
  have cross {H K : G.Subgraph} (hH : H ∈ r.parts) (hK : K ∈ s.parts) :
      Disjoint H.edgeSet K.edgeSet :=
    (disjoint_coe.mpr hd).mono (edge_subset r hH) (edge_subset s hK)
  -- A subgraph cannot occur on both sides: any one of its edges would occur twice.
  have hparts : Disjoint r.parts s.parts := by
    refine disjoint_left.mpr fun H hr hs => ?_
    obtain ⟨e, he⟩ := r.edges_nonempty H hr
    exact Set.disjoint_left.mp (cross hr hs) he he
  refine ⟨⟨r.parts ∪ s.parts, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro H hH
    exact (mem_union.mp hH).elim (r.piece H) (s.piece H)
  · intro H hH
    exact (mem_union.mp hH).elim (r.edges_nonempty H) (s.edges_nonempty H)
  · rw [coe_union]
    exact r.disjoint.union s.disjoint (fun _ hH _ hK _ => cross hH hK)
  · rw [set_biUnion_union, r.cover, s.cover, coe_union]
  · rw [card_union_of_disjoint hparts]
    exact Nat.add_le_add r.card_le s.card_le

open scoped Classical in
private theorem realize_subset [Fintype G.edgeSet] {E : Finset (Sym2 V)} {k : ℕ} (h : Pack E k)
    (hE : E ⊆ G.edgeFinset) : Nonempty (Realization G E k) := by
  induction h with
  | empty => exact ⟨⟨∅, by simp, by simp, by simp, by simp, by simp⟩⟩
  | single _ => exact realize_edge (mem_edgeFinset.mp (hE (mem_singleton_self _)))
  | cycle hp =>
    exact realize_cycle hp (fun _ he => mem_edgeFinset.mp (hE (List.mem_toFinset.mpr he)))
  | union _ _ hd ihE ihF =>
    obtain ⟨r⟩ := ihE (subset_union_left.trans hE)
    obtain ⟨s⟩ := ihF (subset_union_right.trans hE)
    exact realize_union r s hd
  | mono _ hab ih =>
    obtain ⟨r⟩ := ih hE
    exact ⟨{ r with card_le := r.card_le.trans hab }⟩

open scoped Classical in
/-- Realize a packing of all edges of `G` as an edge decomposition by cycles and single edges.
The edge and neighbor `Fintype`s may be inferred classically or supplied by the caller. -/
theorem realize (G : SimpleGraph V) [Fintype G.edgeSet] [LocallyFinite G] {k : ℕ}
    (h : Pack G.edgeFinset k) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, (H.coe.Connected ∧ H.coe.IsRegularOfDegree 2) ∨ H.coe.edgeFinset.card = 1) ∧
      SimpleGraph.IsDecomposition G D ∧ D.card ≤ k := by
  obtain ⟨r⟩ := realize_subset (G := G) h Subset.rfl
  exact ⟨r.parts, r.piece, ⟨r.disjoint, r.cover.trans G.coe_edgeFinset⟩, r.card_le⟩

end EG
