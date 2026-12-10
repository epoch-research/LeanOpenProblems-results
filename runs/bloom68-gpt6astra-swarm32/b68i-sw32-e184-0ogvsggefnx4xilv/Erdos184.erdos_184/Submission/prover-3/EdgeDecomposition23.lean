import FormalConjecturesUtil

/-! # Decomposition of a finite graph into its individual edges -/

namespace SimpleGraph
namespace Subgraph

variable {V : Type*} {G : SimpleGraph V}

/-- The subgraph consisting of a specified edge and its endpoints. -/
def ofEdge (e : G.edgeSet) : G.Subgraph where
  verts := {v | v ∈ (e : Sym2 V)}
  Adj a b := s(a, b) = (e : Sym2 V)
  adj_sub h := by
    rw [← G.mem_edgeSet, h]
    exact e.property
  edge_vert h := by
    change _ ∈ (e : Sym2 V)
    rw [← h]
    simp
  symm := ⟨by
    intro a b h
    rw [Sym2.eq_swap]
    exact h⟩

@[simp] theorem edgeSet_ofEdge (e : G.edgeSet) : (ofEdge e).edgeSet = {(e : Sym2 V)} := by
  ext z
  induction z using Sym2.inductionOn with
  | hf a b => rfl

theorem ofEdge_injective : Function.Injective (ofEdge (G := G)) := by
  intro e f h
  apply Subtype.ext
  have he := congrArg Subgraph.edgeSet h
  simpa using he

open scoped Classical in
@[simp] theorem card_edgeFinset_coe_eq_ncard [Fintype V] (H : G.Subgraph) :
    H.coe.edgeFinset.card = H.edgeSet.ncard := by
  rw [← H.image_coe_edgeSet_coe]
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  rw [Set.ncard_eq_toFinset_card']
  rfl

open scoped Classical in
@[simp] theorem card_edgeFinset_coe_ofEdge [Fintype V] (e : G.edgeSet) :
    (ofEdge e).coe.edgeFinset.card = 1 := by
  rw [card_edgeFinset_coe_eq_ncard, edgeSet_ofEdge]
  simp

end Subgraph

open scoped Classical in
/-- Every finite graph has the canonical decomposition into its individual edges. -/
theorem exists_edge_decomposition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  classical
  let D := Finset.univ.image (Subgraph.ofEdge (G := G))
  refine ⟨D, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
    exact Subgraph.card_edgeFinset_coe_ofEdge e
  · constructor
    · intro H hH K hK hne
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hK
      change Disjoint (Subgraph.ofEdge e).edgeSet (Subgraph.ofEdge f).edgeSet
      rw [Subgraph.edgeSet_ofEdge, Subgraph.edgeSet_ofEdge]
      exact Set.disjoint_singleton.mpr (fun hef => hne (congrArg Subgraph.ofEdge (Subtype.ext hef)))
    · ext e
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨H, hH, he⟩
        exact H.edgeSet_subset he
      · intro he
        refine ⟨Subgraph.ofEdge ⟨e, he⟩, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨⟨e, he⟩, Finset.mem_univ _, rfl⟩
        · simp
  · rw [Finset.card_image_of_injective _ Subgraph.ofEdge_injective, Finset.card_univ]
    exact G.edgeFinset_card.symm

end SimpleGraph
