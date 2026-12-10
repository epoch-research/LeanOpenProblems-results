import Submission.Setup

/-! Independent checks of the exact edge predicates in Erdős 184. -/

namespace Audit184
open SimpleGraph E184Base
open scoped Classical

universe u
variable {V : Type u} {G : SimpleGraph V}

/-- Edges of the original graph, not vertices, must belong to exactly one part. -/
theorem decomposition_iff_unique (D : Finset G.Subgraph) :
    IsDecomposition G D ↔ ∀ e ∈ G.edgeSet, ∃! H : G.Subgraph, H ∈ D ∧ e ∈ H.edgeSet := by
  constructor
  · rintro ⟨hd, hu⟩ e he
    apply pairwiseDisjoint_unique hd
    change e ∈ ⋃ H ∈ D, H.edgeSet
    rwa [hu]
  · intro h
    constructor
    · intro A hA B hB hAB
      apply Set.disjoint_left.mpr
      intro e heA heB
      exact hAB ((h e (A.edgeSet_subset heA)).unique ⟨hA, heA⟩ ⟨hB, heB⟩)
    · ext e
      constructor
      · intro he
        obtain ⟨H, _, heH⟩ := Set.mem_iUnion₂.mp he
        exact H.edgeSet_subset heH
      · intro he
        obtain ⟨H, ⟨hH, heH⟩, _⟩ := h e he
        exact Set.mem_iUnion₂.mpr ⟨H, hH, heH⟩

/-- The empty decomposition works exactly on edgeless graphs, on any vertex type. -/
theorem empty_decomposition_iff (G : SimpleGraph V) :
    IsDecomposition G (∅ : Finset G.Subgraph) ↔ G = ⊥ := by
  constructor
  · intro h
    simpa using h.2.symm
  · rintro rfl
    simp [IsDecomposition]

/-- Restricting to the vertex subtype cannot lose, create, or identify edges. -/
theorem coe_edge_count [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  exact (Set.ncard_eq_toFinset_card' _).symm

theorem one_edge_iff [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = 1 ↔ ∃ e : Sym2 V, H.edgeSet = {e} := by
  rw [coe_edge_count, Set.ncard_eq_one]

private theorem singleton_piece_exists (G : SimpleGraph V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} := by
  induction e using Sym2.ind with
  | h v w => exact ⟨G.subgraphOfAdj he, SimpleGraph.edgeSet_subgraphOfAdj he⟩

private noncomputable def edgePiece (G : SimpleGraph V) (e : G.edgeSet) : G.Subgraph :=
  (singleton_piece_exists G e.2).choose

@[simp] private theorem edgePiece_edgeSet (G : SimpleGraph V) (e : G.edgeSet) :
    (edgePiece G e).edgeSet = {(e : Sym2 V)} := (singleton_piece_exists G e.2).choose_spec

/-- Every finite graph has a decomposition with exactly one single-edge part per edge. -/
theorem single_edge_decomposition [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  classical
  let i : G.edgeSet ↪ G.Subgraph := ⟨edgePiece G, by
    intro e e' h
    apply Subtype.ext
    simpa only [edgePiece_edgeSet, Set.singleton_eq_singleton_iff] using congrArg Subgraph.edgeSet h⟩
  let D := Finset.univ.map i
  have hmem (H : G.Subgraph) : H ∈ D ↔ ∃ e : G.edgeSet, edgePiece G e = H := by
    rw [show D = Finset.univ.map i from rfl, Finset.mem_map]
    constructor
    · rintro ⟨e, _, he⟩; exact ⟨e, he⟩
    · rintro ⟨e, he⟩; exact ⟨e, Finset.mem_univ _, he⟩
  refine ⟨D, ?_, (decomposition_iff_unique D).mpr ?_, ?_⟩
  · intro H hH
    obtain ⟨e, rfl⟩ := (hmem _).mp hH
    exact (one_edge_iff _).mpr ⟨e, edgePiece_edgeSet G e⟩
  · intro e he
    refine ⟨edgePiece G ⟨e, he⟩, ⟨(hmem _).mpr ⟨_, rfl⟩, by simp⟩, ?_⟩
    rintro H ⟨hH, heH⟩
    obtain ⟨a, rfl⟩ := (hmem _).mp hH
    have ha : e = (a : Sym2 V) := by simpa only [edgePiece_edgeSet, Set.mem_singleton_iff] using heH
    exact congrArg (edgePiece G) (Subtype.ext ha.symm)
  · simp [D, SimpleGraph.edgeFinset_card]

/-- In particular no bounded set of graph orders can force failure of the decomposition clause. -/
theorem quadratic_bound [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, IsCycleOrEdge H.coe) ∧
      IsDecomposition G D ∧ D.card ≤ (Fintype.card V).choose 2 := by
  obtain ⟨D, hD, hpart, hcard⟩ := single_edge_decomposition G
  exact ⟨D, fun H hH ↦ Or.inr (hD H hH), hpart,
    hcard.le.trans G.card_edgeFinset_le_card_choose_two⟩

end Audit184
