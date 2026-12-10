import Mathlib

/-!
# Greedy copies of finite trees and forests

A nonempty finite host whose degrees are at least `q - 1` contains every
`q`-vertex tree, and hence every `q`-vertex forest. The copies are not required
to be induced. The proof removes a leaf and then extends the smaller copy to
an unused neighbor. Only Mathlib's proved graph-theoretic lemmas are used.
-/

namespace Erdos713

open SimpleGraph
open scoped Classical

namespace TreeEmbedding

/-- If a vertex in the image of `f` has at least as many neighbors as there are
vertices in the domain, one of its neighbors is outside the image. The vertex
itself is in the image but is not its own neighbor. -/
lemma exists_adj_notMem_range {A B : Type*} [Fintype A] [Fintype B]
    (H : SimpleGraph B) [DecidableRel H.Adj] (f : A → B) (a : A)
    (hdeg : Fintype.card A ≤ H.degree (f a)) :
    ∃ b : B, H.Adj (f a) b ∧ b ∉ Set.range f := by
  by_contra! h
  have hsub : H.neighborFinset (f a) ⊆ Finset.univ.image f := by
    intro b hb
    obtain ⟨a', ha'⟩ := h b (by simpa only [mem_neighborFinset] using hb)
    exact Finset.mem_image.mpr ⟨a', Finset.mem_univ _, ha'⟩
  have hstrict : H.neighborFinset (f a) ⊂ Finset.univ.image f := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have ha : f a ∈ H.neighborFinset (f a) := by
      rw [heq]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact H.irrefl (by simpa only [mem_neighborFinset] using ha)
  have hlt := Finset.card_lt_card hstrict
  have hle : (Finset.univ.image f).card ≤ Fintype.card A :=
    (Finset.card_image_le).trans_eq (Finset.card_univ)
  rw [card_neighborFinset_eq_degree] at hlt
  omega

/-- Extend a copy after deleting a leaf, provided a fresh neighbor of its
parent has been found. -/
lemma isContained_of_leaf {V W : Type*} (T : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (u : ({v}ᶜ : Set V))
    (huniq : ∀ x : V, T.Adj v x → x = u)
    (f : Copy (T.induce {v}ᶜ) H) (w : W)
    (hadj : H.Adj (f u) w) (hfresh : w ∉ Set.range f) : T ⊑ H := by
  let g : V → W := fun x => if hx : x = v then w else f ⟨x, hx⟩
  refine ⟨{ toHom := { toFun := g, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro x y hxy
    by_cases hx : x = v
    · subst x
      have hy : y ≠ v := hxy.ne.symm
      have hyu : (⟨y, hy⟩ : ({v}ᶜ : Set V)) = u := Subtype.ext (huniq y hxy)
      simpa only [g, dif_pos rfl, dif_neg hy, hyu] using hadj.symm
    · by_cases hy : y = v
      · subst y
        have hxu : (⟨x, hx⟩ : ({v}ᶜ : Set V)) = u := Subtype.ext (huniq x hxy.symm)
        simpa only [g, dif_pos rfl, dif_neg hx, hxu] using hadj
      · simpa only [g, dif_neg hx, dif_neg hy, Copy.toHom_apply] using
          f.toHom.map_adj (show (T.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  · intro x y hxy
    change g x = g y at hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · simp only [g, dif_pos hx, dif_neg hy] at hxy
      exact (hfresh ⟨⟨y, hy⟩, hxy.symm⟩).elim
    · simp only [g, dif_neg hx, dif_pos hy] at hxy
      exact (hfresh ⟨⟨x, hx⟩, hxy⟩).elim
    · simp only [g, dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (f.injective hxy)

end TreeEmbedding

/-- A nonempty host with minimum degree at least `q - 1` contains every finite
`q`-vertex tree as a (not necessarily induced) subgraph. -/
theorem tree_isContained_of_card_sub_one_le_degree {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty W]
    (T : SimpleGraph V) (hT : T.IsTree) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ w : W, Fintype.card V - 1 ≤ H.degree w) : T ⊑ H := by
  induction hn : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hsmall : Fintype.card V ≤ 1
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hsmall
      obtain ⟨w⟩ := ‹Nonempty W›
      refine ⟨{ toHom := { toFun := (fun _ => w), map_rel' := ?_ }, injective' := ?_ }⟩
      · intro x y hxy
        exact (hxy.ne (Subsingleton.elim x y)).elim
      · exact fun _ _ _ => Subsingleton.elim _ _
    · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
      have hcard : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
        rw [Fintype.card_compl_set]
        simp
      have hT' : (T.induce {v}ᶜ).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
      obtain ⟨f⟩ := ih (Fintype.card ({v}ᶜ : Set V)) (by rw [hcard]; omega)
        (T.induce {v}ᶜ) hT' (fun w => by rw [hcard]; exact (Nat.sub_le _ _).trans (hdeg w)) rfl
      obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      let u' : ({v}ᶜ : Set V) := ⟨u, hu.ne.symm⟩
      obtain ⟨w, hw, hfresh⟩ := TreeEmbedding.exists_adj_notMem_range H f u'
        (by rw [hcard]; exact hdeg (f u'))
      exact TreeEmbedding.isContained_of_leaf T H v u' huniq f w hw hfresh

/-- The corresponding greedy-copy theorem for forests, obtained by extending
the forest to a tree on the same vertex set. -/
theorem forest_isContained_of_card_sub_one_le_degree {V W : Type*}
    [Fintype V] [Fintype W] [Nonempty W]
    (F : SimpleGraph V) (hF : F.IsAcyclic) (H : SimpleGraph W) [DecidableRel H.Adj]
    (hdeg : ∀ w : W, Fintype.card V - 1 ≤ H.degree w) : F ⊑ H := by
  cases isEmpty_or_nonempty V with
  | inl h => exact IsContained.of_isEmpty
  | inr h =>
    obtain ⟨T, hFT, _, hT⟩ :=
      (connected_top (V := V)).exists_isTree_le_of_le_of_isAcyclic le_top hF
    exact (IsContained.of_le hFT).trans (tree_isContained_of_card_sub_one_le_degree T hT H hdeg)

end Erdos713
