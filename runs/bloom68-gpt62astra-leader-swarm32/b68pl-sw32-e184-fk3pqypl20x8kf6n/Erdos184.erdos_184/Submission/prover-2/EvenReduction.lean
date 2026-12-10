import Submission.Parity
open SimpleGraph Filter
open scoped Classical
namespace Erdos184
universe u
variable {V : Type u} {G H : SimpleGraph V}
def extendPart (h : H ≤ G) (S : H.Subgraph) : G.Subgraph where
  verts := S.verts
  Adj := S.Adj
  adj_sub hx := h (S.adj_sub hx)
  edge_vert := S.edge_vert
  symm := S.symm
@[simp] lemma extendPart_coe (h : H ≤ G) (S : H.Subgraph) : (extendPart h S).coe = S.coe := rfl
@[simp] lemma extendPart_edgeSet (h : H ≤ G) (S : H.Subgraph) : (extendPart h S).edgeSet = S.edgeSet := rfl
def edgePart (e : Sym2 V) (he : e ∈ G.edgeSet) : G.Subgraph where
  verts := Set.univ
  Adj x y := s(x,y) = e
  adj_sub := fun a ↦ G.mem_edgeSet.mp (a ▸ he)
  edge_vert := fun _ ↦ Set.mem_univ _
  symm := ⟨fun x y h ↦ by simpa only [Sym2.eq_swap] using h⟩
@[simp] lemma edgePart_edgeSet (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (edgePart e he).edgeSet = {e} := by ext x; induction x using Sym2.ind; rfl
lemma ncard_part_eq_coe [Fintype V] (S : G.Subgraph) : S.edgeSet.ncard = S.coe.edgeFinset.card := by
  classical
  calc S.edgeSet.ncard = S.coe.edgeSet.ncard := by
          rw [← S.image_coe_edgeSet_coe, Set.ncard_image_of_injective _
            (Sym2.map.injective Subtype.val_injective)]
       _ = _ := by rw [← Set.fintypeCard_eq_ncard, edgeFinset_card]
@[simp] lemma edgePart_card [Fintype V] (e : Sym2 V) (he : e ∈ G.edgeSet) :
    (edgePart e he).coe.edgeFinset.card = 1 := by
  rw [← ncard_part_eq_coe, edgePart_edgeSet, Set.ncard_singleton]
theorem add_singleton_edges [Fintype V] (h : H ≤ G)
    (P : {X : Type u} → [Fintype X] → SimpleGraph X → Prop)
    (single : ∀ {X : Type u} [Fintype X] (K : SimpleGraph X), K.edgeFinset.card = 1 → P K)
    {D : Finset H.Subgraph} (hparts : ∀ S ∈ D, P S.coe) (hD : IsDecomposition H D) :
    ∃ E : Finset G.Subgraph, (∀ S ∈ E, P S.coe) ∧ IsDecomposition G E ∧
      E.card ≤ D.card + (G \ H).edgeSet.ncard := by
  classical
  let f := extendPart h
  let R := G \ H
  have hR : R.edgeSet ⊆ G.edgeSet := edgeSet_subset_edgeSet.mpr sdiff_le
  let g : R.edgeSet → G.Subgraph := fun e ↦ edgePart e.1 (hR e.2)
  have hg (e : R.edgeSet) : (g e).edgeSet = {e.1} := edgePart_edgeSet ..
  let A := D.image f
  let B := Finset.univ.image g
  refine ⟨A ∪ B, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rcases Finset.mem_union.mp hS with ha | hb
    · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp ha
      exact hparts T hT
    · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hb
      exact single _ (edgePart_card ..)
  · rw [Finset.coe_union]
    apply Set.PairwiseDisjoint.union
    · intro S hS T hT hne
      obtain ⟨U, hsD, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨W, htD, rfl⟩ := Finset.mem_image.mp hT
      exact hD.1 hsD htD (fun he ↦ hne (congrArg f he))
    · intro S hS T hT hne
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hT
      change Disjoint (g s).edgeSet (g t).edgeSet
      simpa only [hg, Set.disjoint_singleton] using
        (show s.1 ≠ t.1 from fun ht ↦ hne (congrArg g (Subtype.ext ht)))
    · intro S hS T hT _
      obtain ⟨U, hsD, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hT
      rw [hg, Set.disjoint_singleton_right]
      have he : e.1 ∈ G.edgeSet \ H.edgeSet := (edgeSet_sdiff ..) ▸ e.2
      exact fun hc ↦ he.2 (U.edgeSet_subset hc)
  · apply Set.Subset.antisymm
    · intro e he
      obtain ⟨S, -, hS⟩ := Set.mem_iUnion₂.mp he
      exact S.edgeSet_subset hS
    · intro e he
      by_cases hH : e ∈ H.edgeSet
      · rw [← hD.2] at hH
        obtain ⟨S, hS, hs⟩ := Set.mem_iUnion₂.mp hH
        exact Set.mem_iUnion₂.mpr ⟨f S, Finset.mem_union_left B (Finset.mem_image_of_mem f hS), hs⟩
      · have heR : e ∈ R.edgeSet := by rw [show R = _ from rfl, edgeSet_sdiff]; exact ⟨he, hH⟩
        let i : R.edgeSet := ⟨e, heR⟩
        exact Set.mem_iUnion₂.mpr ⟨g i, Finset.mem_union_right A
          (Finset.mem_image_of_mem g (Finset.mem_univ i)), by simp [hg, i]⟩
  · calc (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le ..
         _ ≤ D.card + Finset.univ.card := add_le_add Finset.card_image_le Finset.card_image_le
         _ = _ := by rw [Finset.card_univ, Set.fintypeCard_eq_ncard]
end Erdos184
