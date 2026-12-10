import FormalConjecturesUtil

/-! Elementary singleton-edge decompositions of finite simple graphs. -/
namespace SimpleGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
open scoped Classical
lemma coe_edgeFinset_card_eq_ncard (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset,
    ← H.image_coe_edgeSet_coe,
    Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
lemma exists_subgraph_edgeSet_singleton (e : Sym2 V) (he : e ∈ G.edgeSet) :
    ∃ H : G.Subgraph, H.edgeSet = {e} := by
  induction e using Sym2.inductionOn with
  | hf v w =>
    exact ⟨G.subgraphOfAdj he, G.edgeSet_subgraphOfAdj he⟩
lemma exists_singleton_edge_decomposition :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      G.IsDecomposition D ∧ D.card = G.edgeFinset.card := by
  classical
  choose H hH using fun e : G.edgeSet =>
    G.exists_subgraph_edgeSet_singleton e.val e.property
  have hHinj : Function.Injective H := by
    intro e e' heq
    apply Subtype.ext
    have hs : ({e.val} : Set (Sym2 V)) = {e'.val} := by
      rw [← hH e, ← hH e', heq]
    simpa only [Set.singleton_eq_singleton_iff] using hs
  refine ⟨Finset.univ.image H, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hK
    rw [G.coe_edgeFinset_card_eq_ncard, hH e, Set.ncard_singleton]
  · constructor
    · rw [Set.pairwiseDisjoint_iff]
      intro K hK L hL hKL
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hK
      obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨x, hx, hx'⟩ := hKL
      rw [hH e, Set.mem_singleton_iff] at hx
      rw [hH e', Set.mem_singleton_iff] at hx'
      congr 1
      exact Subtype.ext (hx.symm.trans hx')
    · ext e
      constructor
      · intro he
        obtain ⟨K, hK, he⟩ := Set.mem_iUnion₂.mp he
        exact K.edgeSet_subset he
      · intro he
        refine Set.mem_iUnion₂.mpr ⟨H ⟨e, he⟩, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
        · rw [hH]
          exact Set.mem_singleton _
  · rw [Finset.card_image_of_injective _ hHinj, Finset.card_univ,
      SimpleGraph.edgeFinset_card]
end SimpleGraph
