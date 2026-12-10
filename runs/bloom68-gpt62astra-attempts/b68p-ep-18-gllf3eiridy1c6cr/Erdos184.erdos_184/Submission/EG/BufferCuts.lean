import Submission.EG.Toolbox

/-! # Edge accounting for the virtual (disjoint-child) search

`fringe E V Q X` is the boundary not incident to the discarded set `X`. It
composes down a chain without charging any edges inside a new parent twice. -/

namespace EG.Buffer
open Finset

noncomputable abbrev fringe (E : Ed) (V Q X : Vs) := cross E Q (V \ (Q ∪ X))

theorem cross_card_le (E : Ed) (A B : Vs) : (cross E A B).card ≤ A.card*B.card := by
  let f : ℕ × ℕ → Sym2 ℕ := fun p => s(p.1,p.2)
  have h : cross E A B ⊆ (A ×ˢ B).image f := by
    intro e h
    obtain ⟨_,x,hx,y,hy,rfl⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩
  simpa only [card_product] using (card_le_card h).trans card_image_le

theorem inside_on_eq {V : Vs} {E : Ed} (hon : On V E) : inside E V = E := by
  apply Subset.antisymm (filter_subset ..)
  intro e he
  induction e using Sym2.inductionOn with | _ x y =>
    obtain ⟨hx,hy,_⟩ := hon x y he
    exact adj_inside.mpr ⟨he,hx,hy⟩

theorem cross_induced {P S T : Vs} {E : Ed} (hs : S ⊆ P) (ht : T ⊆ P) :
    cross (inside E P) S T = cross E S T := by
  apply Subset.antisymm
  · intro e h
    obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
    exact adj_cross.mpr ⟨(adj_inside.mp he).1,.inl ⟨hx,hy⟩⟩
  · intro e h
    obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
    exact adj_cross.mpr ⟨adj_inside.mpr ⟨he,hs hx,ht hy⟩,.inl ⟨hx,hy⟩⟩

/-- No edge is lost other than a thin crossing or an edge with a discarded end. -/
theorem split_edge_count (E : Ed) (P S Z : Vs) :
    let T := P \ (S ∪ Z)
    (inside E P).card ≤ (inside E S).card + (inside E T).card +
      (cross E S T).card + P.card*Z.card := by
  let T := P \ (S ∪ Z)
  have sub : inside E P ⊆ inside E S ∪ inside E T ∪ cross E S T ∪ cross E P Z := by
    intro e h
    obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
    simp only [mem_union,adj_cross,adj_inside,T,mem_sdiff,he,hx,hy,true_and]
    tauto
  have h₁ := card_union_le (inside E S) (inside E T)
  have h₂ := card_union_le (inside E S ∪ inside E T) (cross E S T)
  have h₃ := card_union_le (inside E S ∪ inside E T ∪ cross E S T) (cross E P Z)
  have hz := cross_card_le E P Z
  change _ ≤ (inside E S).card + (inside E T).card + (cross E S T).card + _
  have := card_le_card sub
  omega

theorem right_fringe (E : Ed) (P S Z : Vs) :
    fringe E P (P \ (S ∪ Z)) Z ⊆ cross E S (P \ (S ∪ Z)) := by
  intro e h
  obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
  apply adj_cross.mpr ⟨he,.inr ⟨?_,hx⟩⟩
  simp only [mem_sdiff,mem_union] at hy; tauto

@[simp] theorem fringe_self (E : Ed) (P X : Vs) : fringe E P P X = ∅ := by
  have h : P \ (P ∪ X) = ∅ := sdiff_eq_empty_iff_subset.mpr subset_union_left
  simp [fringe,h,cross]

/-- Composing searches only charges new thin edges inside the current part. -/
theorem fringe_nested {E : Ed} {V P Q X Y : Vs} (hq : Q ⊆ P) :
    fringe E V Q (X ∪ Y) ⊆ fringe E V P X ∪ fringe E P Q Y := by
  intro e h
  obtain ⟨he,x,hx,y,hy,rfl⟩ := mem_filter.mp h
  simp only [mem_sdiff,mem_union] at hy
  rw [mem_union]
  by_cases hp : y ∈ P
  · right; exact adj_cross.mpr ⟨he,.inl ⟨hx,mem_sdiff.mpr ⟨hp,by simp only [mem_union]; tauto⟩⟩⟩
  · left; exact adj_cross.mpr ⟨he,.inl ⟨hq hx,mem_sdiff.mpr ⟨hy.1,by simp only [mem_union]; tauto⟩⟩⟩

theorem fringe_card_nested {E : Ed} {V P Q X Y : Vs} (hq : Q ⊆ P) :
    (fringe E V Q (X ∪ Y)).card ≤ (fringe E V P X).card + (fringe E P Q Y).card :=
  (card_le_card (fringe_nested hq)).trans (card_union_le ..)

end EG.Buffer
