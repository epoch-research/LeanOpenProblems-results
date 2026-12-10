import FormalConjecturesUtil

/-! # Lower bounds on the number of edges surviving vertex deletion -/

open SimpleGraph Finset
namespace Erdos571.Regularization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Removing vertices `T` from the vertex set of a graph loses at most their sum of degrees. -/
theorem card_edges_le_induce_compl_add_degrees (T : Finset V) :
    G.edgeFinset.card ≤ (G.induce (↑(Tᶜ) : Set V)).edgeFinset.card + ∑ v ∈ T, G.degree v := by
  let K := G.edgeFinset.filter fun e ↦ e.toFinset ⊆ Tᶜ
  let D := T.biUnion fun v ↦ G.incidenceFinset v
  have h : G.edgeFinset ⊆ K ∪ D := by
    intro e he
    by_cases heT : e.toFinset ⊆ Tᶜ
    · exact mem_union_left _ (mem_filter.mpr ⟨he,heT⟩)
    · obtain ⟨v, hv, hvT⟩ := Finset.not_subset.mp heT
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨v, by simpa using hvT, (G.mem_incidenceFinset ..).mpr ⟨?_, ?_⟩⟩
      · exact mem_edgeFinset.mp he
      · exact Sym2.mem_toFinset.mp hv
  calc
    G.edgeFinset.card ≤ (K ∪ D).card := card_le_card h
    _ ≤ K.card + D.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_filter_edgeFinset_toFinset_subset (G:=G) Tᶜ).le
      (by simpa [D] using (card_biUnion_le (s:=T) (t:=fun v ↦ G.incidenceFinset v)))

/-- Internal version: degrees are measured in the subgraph induced by `S`. -/
theorem card_induce_edges_le_sdiff_add_degrees (S T : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ (G.induce ((S \ T : Finset V) : Set V)).edgeFinset.card
      + ∑ v ∈ (univ.filter fun v : (S:Set V) ↦ v.val ∈ T), (G.induce (S:Set V)).degree v := by
  let U := (univ.filter fun v : (S:Set V) ↦ v.val ∈ T)
  have h := card_edges_le_induce_compl_add_degrees (G.induce (S : Set V)) U
  let e : ((G.induce (S : Set V)).induce (↑(Uᶜ) : Set (S:Set V))) ≃g G.induce ((S \ T : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v.val.val, mem_sdiff.mpr ⟨v.val.prop, by simpa [U] using v.prop⟩⟩
      invFun := fun v ↦ ⟨⟨v.val, (mem_sdiff.mp v.prop).1⟩, by simpa [U] using (mem_sdiff.mp v.prop).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  simpa only [e.card_edgeFinset_eq] using h

end Erdos571.Regularization
