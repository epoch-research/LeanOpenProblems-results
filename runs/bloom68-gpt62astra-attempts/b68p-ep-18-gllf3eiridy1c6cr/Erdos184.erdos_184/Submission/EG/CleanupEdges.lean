import Submission.EG.Toolbox

/-! # Disjoint edge accounting for the weak-cut recursion -/

namespace EG.Cleanup
open Finset

/-- A partial cover with two budgets: `p` bounds the price `K` times the
number of output pieces, and `h` bounds the number of edges in the heap. -/
def Accounted (K : ℕ) (E : Ed) (p h : ℕ) : Prop :=
  ∃ R ⊆ E, ∃ c : ℕ, Covers (E \ R) c ∧ K*c ≤ p ∧ R.card ≤ h

theorem Accounted.mono {K p p' h h' : ℕ} {E : Ed} (a : Accounted K E p h)
    (hp : p ≤ p') (hh : h ≤ h') : Accounted K E p' h' := by
  obtain ⟨R,hR,c,hc,hp₀,hh₀⟩ := a
  exact ⟨R,hR,c,hc,hp₀.trans hp,hh₀.trans hh⟩

theorem Accounted.of_cover (K : ℕ) {c : ℕ} {E : Ed} (cov : Covers E c) :
    Accounted K E (K*c) 0 :=
  ⟨∅,empty_subset _,c,by simpa using cov,le_rfl,by simp⟩

theorem Accounted.heap (K : ℕ) (E : Ed) : Accounted K E 0 E.card :=
  ⟨E,Subset.rfl,0,by simpa using covers_singles (∅ : Ed),by simp,le_rfl⟩

theorem Accounted.union {K p q h j : ℕ} {E F : Ed} (a : Accounted K E p h)
    (b : Accounted K F q j) (hd : Disjoint E F) : Accounted K (E ∪ F) (p+q) (h+j) := by
  obtain ⟨R,hR,c,hc,hcp,hRh⟩ := a
  obtain ⟨T,hT,d,hdc,hdq,hTj⟩ := b
  refine ⟨R ∪ T,union_subset_union hR hT,c+d,?_,?_,(card_union_le ..).trans (Nat.add_le_add hRh hTj)⟩
  · have eqn : (E ∪ F) \ (R ∪ T) = (E \ R) ∪ (F \ T) := by
      ext e
      have hRT : e ∈ R → e ∈ E := fun he => hR he
      have hTF : e ∈ T → e ∈ F := fun he => hT he
      have hap : e ∈ E → e ∈ F → False := fun he hf => disjoint_left.mp hd he hf
      simp only [mem_union, mem_sdiff]
      tauto
    rw [eqn]
    exact hc.union hdc (hd.mono sdiff_subset sdiff_subset)
  · simpa only [Nat.mul_add] using Nat.add_le_add hcp hdq

/-- Remove the thin cut, then take all remaining edges inside `S ∪ Z` for
the first child. This assigns every edge internal to the duplicated separator
`Z` only once. The second child's edges lie entirely outside `S`. -/
theorem split_edges {V S Z : Vs} {E : Ed} (hon : On V E) :
    ∃ F G : Ed, Disjoint F G ∧ F ∪ G = E \ cross E S (V \ (S ∪ Z)) ∧
      On (S ∪ Z) F ∧ On (V \ S) G := by
  let T := cross E S (V \ (S ∪ Z))
  let F := inside (E \ T) (S ∪ Z)
  have hF : F ⊆ E \ T := filter_subset ..
  refine ⟨F,(E \ T) \ F,disjoint_sdiff,union_sdiff_of_subset hF,
    (hon.mono Subset.rfl (show E \ T ⊆ E from sdiff_subset)).inside _,?_⟩
  intro x y he
  obtain ⟨hm,hnF⟩ := mem_sdiff.mp he
  obtain ⟨heE,hnT⟩ := mem_sdiff.mp hm
  obtain ⟨hx,hy,hne⟩ := hon _ _ heE
  have hf : ¬ (x ∈ S ∪ Z ∧ y ∈ S ∪ Z) := fun h => hnF (adj_inside.mpr ⟨hm,h⟩)
  have ht : ¬ (x ∈ S ∧ y ∈ V \ (S ∪ Z) ∨ y ∈ S ∧ x ∈ V \ (S ∪ Z)) :=
    fun h => hnT (adj_cross.mpr ⟨heE,h⟩)
  simp only [mem_sdiff, mem_union] at hf ht ⊢
  tauto

end EG.Cleanup
