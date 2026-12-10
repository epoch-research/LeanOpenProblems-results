import FormalConjecturesUtil
/-! # Decomposition into individual edges -/
open SimpleGraph
namespace Erdos184
open scoped Classical in
theorem singletons {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ D : Finset G.Subgraph, (∀ H ∈ D, H.coe.edgeFinset.card = 1) ∧
      IsDecomposition G D ∧ D.card = G.edgeFinset.card := by
  classical
  have ex (e : G.edgeSet) : ∃ H : G.Subgraph, H.edgeSet = {e.val} := by
    obtain ⟨p,hp⟩ := Sym2.mk_surjective e.val
    obtain ⟨x,y⟩ := p
    change s(x,y) = e.val at hp
    exact ⟨G.subgraphOfAdj (by simpa only [← G.mem_edgeSet, hp] using e.property : G.Adj x y),
      (edgeSet_subgraphOfAdj _).trans (by rw [hp])⟩
  choose a ha using ex
  have inj : Function.Injective a := by
    intro e f h
    apply Subtype.ext
    simpa [ha] using congrArg Subgraph.edgeSet h
  refine ⟨Finset.univ.image a, ?_, ?_, ?_⟩
  · intro H hH
    obtain ⟨e,-,rfl⟩ := Finset.mem_image.mp hH
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
    let E : Set (Sym2 V) := (a e).edgeSet
    have eqcard : Fintype.card (a e).coe.edgeSet = Fintype.card E := by
      let g : Sym2 (a e).verts ↪ Sym2 V := ⟨Sym2.map Subtype.val,
        Sym2.map.injective Subtype.val_injective⟩
      let eqv : (a e).coe.edgeSet ≃ E := (Equiv.Set.image g _ g.injective).trans
        (Equiv.setCongr (a e).image_coe_edgeSet_coe)
      exact Fintype.card_congr eqv
    rw [eqcard]
    simp [E, ha]
  · constructor
    · intro H hH H' hH' hn
      obtain ⟨e,-,rfl⟩ := Finset.mem_image.mp hH
      obtain ⟨f,-,rfl⟩ := Finset.mem_image.mp hH'
      have hne : e.val ≠ f.val := fun h => hn (congrArg a (Subtype.ext h))
      change Disjoint (a e).edgeSet (a f).edgeSet
      simpa [ha] using hne
    · ext e
      simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
      constructor
      · rintro ⟨H,⟨x,rfl⟩,he⟩
        exact (a x).edgeSet_subset he
      · intro he
        exact ⟨a ⟨e,he⟩, ⟨⟨e,he⟩,rfl⟩, by simp [ha]⟩
  · rw [Finset.card_image_of_injective _ inj, G.edgeSet_univ_card]
end Erdos184
