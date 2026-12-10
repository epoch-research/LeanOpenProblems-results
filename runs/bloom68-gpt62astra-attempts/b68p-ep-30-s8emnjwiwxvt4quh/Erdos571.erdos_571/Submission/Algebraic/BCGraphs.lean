import Mathlib

/-! # From edge levels to simple graphs and padding -/
namespace BC
open SimpleGraph Finset

/-- The bipartite graph of a relation, with distinct vertex tags even when the
two affine point spaces are the same. -/
def relationGraph {X Y : Type} (g : X → Y → Prop) : SimpleGraph (X ⊕ Y) where
  Adj x y := match x, y with
    | .inl x, .inr y | .inr y, .inl x => g x y
    | _, _ => False
  symm := ⟨by rintro (x|x) (y|y) <;> simp⟩
  loopless := ⟨by rintro (x|x) <;> simp⟩

open Classical in
theorem relationGraph_edges {X Y : Type} [Fintype X] [Fintype Y] (g : X → Y → Prop) :
    (univ.filter (fun e : X × Y ↦ g e.1 e.2)).card ≤ (relationGraph g).edgeFinset.card := by
  let f (e : {e : X × Y // g e.1 e.2}) : (relationGraph g).edgeSet :=
    ⟨s(Sum.inl e.val.1, Sum.inr e.val.2),e.property⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x,y⟩,hx⟩ ⟨⟨x',y'⟩,hy⟩ he
    have h := congrArg Subtype.val he
    simpa [f, Sym2.eq_iff] using h
  simpa [edgeFinset_card, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

/-- Padding preserves freeness for forbidden graphs without isolated vertices. -/
theorem free_map_no_isolates {U V W : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (he : ∀ u, ∃ u', H.Adj u u') (hf : H.Free G) (e : V ↪ W) : H.Free (G.map e) := by
  rintro ⟨f⟩
  have hm (u : U) : ∃ v, e v = f u := by
    obtain ⟨u',hu⟩ := he u
    obtain ⟨v,_,_,hv,_⟩ := (map_adj e G _ _).mp (f.toHom.map_adj hu)
    exact ⟨v,hv⟩
  choose h hh using hm
  apply hf
  refine ⟨⟨⟨h,?_⟩,?_⟩⟩
  · intro x y hxy
    exact (map_adj_apply.mp (by simpa [hh] using f.toHom.map_adj hxy : (G.map e).Adj (e (h x)) (e (h y))))
  · intro x y hxy
    apply f.injective
    simpa [hh] using congrArg e hxy

open Classical in
theorem edges_le_extremal_padded {U V : Type*} [Fintype V] {H : SimpleGraph U} {G : SimpleGraph V}
    (he : ∀ u, ∃ u', H.Adj u u') (hf : H.Free G) {n : ℕ} (hn : Fintype.card V ≤ n) :
    G.edgeFinset.card ≤ extremalNumber n H := by
  obtain ⟨e⟩ : Nonempty (V ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa)
  simpa using card_edgeFinset_le_extremalNumber (free_map_no_isolates he hf e)

end BC
