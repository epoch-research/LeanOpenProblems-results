import FormalConjecturesUtil

/-! # Decomposition into single edges for Erdős Problem 184 -/

open SimpleGraph

namespace Erdos184

variable {V : Type*} [Fintype V]

open scoped Classical in
private theorem coe_edgeFinset_card_eq_ncard {G : SimpleGraph V} (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [edgeFinset, ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
    Set.ncard_eq_toFinset_card']

open scoped Classical in
/-- Taking one subgraph per unordered edge gives exactly as many pieces as there are edges. -/
theorem exists_singleEdge_decomposition_card_eq (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  classical
  have ends_adj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
    rw [← G.mem_edgeSet, Sym2.mk, Quot.out_eq]
    exact e.property
  let piece (e : G.edgeSet) := G.subgraphOfAdj (ends_adj e)
  have edge_piece (e : G.edgeSet) : (piece e).edgeSet = {e.val} := by
    exact (edgeSet_subgraphOfAdj (ends_adj e)).trans (congrArg singleton e.val.out_eq)
  let D := Finset.univ.image piece
  have mem_D {H : G.Subgraph} : H ∈ D ↔ ∃ e, piece e = H := by simp [D]
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    obtain ⟨e, rfl⟩ := mem_D.mp hH
    rw [coe_edgeFinset_card_eq_ncard, edge_piece, Set.ncard_singleton]
  · intro H hH K hK hne
    obtain ⟨e, rfl⟩ := mem_D.mp hH
    obtain ⟨f, rfl⟩ := mem_D.mp hK
    change Disjoint (piece e).edgeSet (piece f).edgeSet
    rw [edge_piece, edge_piece, Set.disjoint_singleton]
    exact fun hef ↦ hne (congrArg piece (Subtype.ext hef))
  · apply Set.Subset.antisymm (Set.iUnion₂_subset fun H _ ↦ H.edgeSet_subset)
    intro e he
    have hm : piece ⟨e, he⟩ ∈ D := mem_D.mpr ⟨_, rfl⟩
    exact Set.mem_iUnion₂_of_mem hm (by rw [edge_piece]; exact Set.mem_singleton e)
  · have hinj : Function.Injective piece := by
      intro e f h
      have hedges := congrArg Subgraph.edgeSet h
      rw [edge_piece, edge_piece] at hedges
      exact Subtype.ext (Set.singleton_injective hedges)
    exact (Finset.card_image_of_injective _ hinj).trans G.edgeSet_univ_card

open scoped Classical in
/-- The single-edge decomposition bound, in the form needed for sparse leftover graphs. -/
theorem exists_singleEdge_decomposition (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card ≤ G.edgeFinset.card := by
  obtain ⟨D, hsingle, hdecomp, hcard⟩ := exists_singleEdge_decomposition_card_eq G
  exact ⟨D, hsingle, hdecomp, hcard.le⟩

end Erdos184
