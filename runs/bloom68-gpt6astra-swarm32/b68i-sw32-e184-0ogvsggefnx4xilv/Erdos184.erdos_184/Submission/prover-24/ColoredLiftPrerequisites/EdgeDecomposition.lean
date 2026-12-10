import FormalConjecturesUtil

/-! Singleton-edge decomposition helper. Quadratic bound only, not the conjecture. -/
namespace SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

def edgeSubgraph (e : G.edgeSet) : G.Subgraph where
  verts := {v | v ∈ e.val}
  Adj v w := s(v, w) = e.val
  adj_sub h := by
    rw [← G.mem_edgeSet, h]
    exact e.property
  edge_vert {v w} h := by
    change v ∈ e.val
    rw [← h]
    exact Sym2.mem_mk_left v w
  symm.symm v w h := by
    rw [Sym2.eq_swap]
    exact h

@[simp]
theorem edgeSet_edgeSubgraph (e : G.edgeSet) : (G.edgeSubgraph e).edgeSet = {e.val} := by
  ext a
  induction a using Sym2.ind with
  | h v w => rfl

theorem edgeSubgraph_injective : Function.Injective G.edgeSubgraph := by
  intro e f h
  apply Subtype.ext
  have he := congrArg Subgraph.edgeSet h
  simpa only [edgeSet_edgeSubgraph, Set.singleton_eq_singleton_iff] using he

variable {G} in
theorem Subgraph.coe_edgeFinset_card_eq_ncard (H : G.Subgraph) [Fintype H.coe.edgeSet] :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset, ← Set.ncard_eq_toFinset_card', ← H.image_coe_edgeSet_coe]
  exact (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm

open scoped Classical in
@[simp]
theorem edgeSubgraph_coe_edgeFinset_card [Fintype V] (e : G.edgeSet) :
    (G.edgeSubgraph e).coe.edgeFinset.card = 1 := by
  rw [Subgraph.coe_edgeFinset_card_eq_ncard, edgeSet_edgeSubgraph]
  exact Set.ncard_singleton _

open scoped Classical in
noncomputable def singleEdgeDecomposition [Fintype V] : Finset G.Subgraph :=
  Finset.univ.image G.edgeSubgraph

open scoped Classical in
@[simp]
theorem mem_singleEdgeDecomposition [Fintype V] (H : G.Subgraph) :
    H ∈ G.singleEdgeDecomposition ↔ ∃ e : G.edgeSet, G.edgeSubgraph e = H := by
  simp [singleEdgeDecomposition]

open scoped Classical in
theorem singleEdgeDecomposition_edges [Fintype V] :
    ∀ H ∈ G.singleEdgeDecomposition, H.coe.edgeFinset.card = 1 := by
  intro H hH
  obtain ⟨e, rfl⟩ := (G.mem_singleEdgeDecomposition H).mp hH
  exact G.edgeSubgraph_coe_edgeFinset_card e

open scoped Classical in
theorem singleEdgeDecomposition_isDecomposition [Fintype V] :
    IsDecomposition G G.singleEdgeDecomposition := by
  constructor
  · intro H hH K hK hHK
    obtain ⟨e, rfl⟩ := (G.mem_singleEdgeDecomposition H).mp hH
    obtain ⟨f, rfl⟩ := (G.mem_singleEdgeDecomposition K).mp hK
    change Disjoint (G.edgeSubgraph e).edgeSet (G.edgeSubgraph f).edgeSet
    rw [edgeSet_edgeSubgraph, edgeSet_edgeSubgraph]
    exact Set.disjoint_singleton.mpr (fun h => hHK (congrArg G.edgeSubgraph (Subtype.ext h)))
  · ext e
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨H, hH, he⟩
      exact H.edgeSet_subset he
    · intro he
      refine ⟨G.edgeSubgraph ⟨e, he⟩, ?_, ?_⟩
      · exact (G.mem_singleEdgeDecomposition _).mpr ⟨⟨e, he⟩, rfl⟩
      · simp

open scoped Classical in
@[simp]
theorem card_singleEdgeDecomposition [Fintype V] :
    G.singleEdgeDecomposition.card = G.edgeFinset.card := by
  rw [singleEdgeDecomposition, Finset.card_image_of_injective _ G.edgeSubgraph_injective]
  exact G.edgeSet_univ_card

open scoped Classical in
theorem exists_single_edge_decomposition [Fintype V] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  exact ⟨G.singleEdgeDecomposition, G.singleEdgeDecomposition_edges,
    G.singleEdgeDecomposition_isDecomposition, G.card_singleEdgeDecomposition⟩

open scoped Classical in
theorem card_singleEdgeDecomposition_le_choose_two [Fintype V] :
    G.singleEdgeDecomposition.card ≤ (Fintype.card V).choose 2 := by
  rw [card_singleEdgeDecomposition]
  exact G.card_edgeFinset_le_card_choose_two

open scoped Classical in
theorem card_singleEdgeDecomposition_le_sq [Fintype V] :
    G.singleEdgeDecomposition.card ≤ (Fintype.card V) ^ 2 :=
  G.card_singleEdgeDecomposition_le_choose_two.trans (Nat.choose_le_pow _ _)

open scoped Classical in
theorem exists_single_edge_decomposition_card_le_sq [Fintype V] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card ∧
      D.card ≤ (Fintype.card V) ^ 2 := by
  exact ⟨G.singleEdgeDecomposition, G.singleEdgeDecomposition_edges,
    G.singleEdgeDecomposition_isDecomposition, G.card_singleEdgeDecomposition,
    G.card_singleEdgeDecomposition_le_sq⟩
end SimpleGraph
