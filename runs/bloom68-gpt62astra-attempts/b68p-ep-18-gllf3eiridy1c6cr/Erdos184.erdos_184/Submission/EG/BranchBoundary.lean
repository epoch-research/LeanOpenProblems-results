import Submission.EG.BranchCuts

/-! # Indexed collision pairs and their physical singleton cost

The index includes the exterior vertex. We test ordered pairs, so even
removing *both* ends of a collision costs at most the number of hits. -/
namespace EG.Branch
open Finset

/-- `(y,x,z)` is a collision candidate at exterior vertex `y`. -/
noncomputable def indices (H : Ed) (O A : Vs) : Finset (ℕ × ℕ × ℕ) :=
  O.biUnion fun y => {y} ×ˢ (((nbr H A y) ×ˢ (nbr H A y)).filter fun p => p.1 ≠ p.2)

@[simp] theorem mem_indices {H : Ed} {O A : Vs} {i : ℕ × ℕ × ℕ} :
    i ∈ indices H O A ↔ i.1 ∈ O ∧ i.2.1 ∈ nbr H A i.1 ∧ i.2.2 ∈ nbr H A i.1 ∧ i.2.1 ≠ i.2.2 := by
  rcases i with ⟨y,x,z⟩; simp [indices,and_assoc]

/-- Bounding the sum of squared column degrees only requires a cap on the
columns and the *edge count*, not a uniform cap summed over all outsiders. -/
theorem indices_card (H : Ed) {O A : Vs} {d : ℕ} (hd : Disjoint O A)
    (hc : ∀ y ∈ O, (nbr H A y).card ≤ d) : (indices H O A).card ≤ d*H.card := by
  let N := nbr H A
  calc
    _ ≤ ∑ y ∈ O, ({y} ×ˢ ((N y ×ˢ N y).filter fun p => p.1 ≠ p.2)).card := card_biUnion_le
    _ ≤ ∑ y ∈ O, d*(N y).card := by
      apply sum_le_sum; intro y hy
      rw [card_product,card_singleton,Nat.one_mul]
      calc
        _ ≤ (N y ×ˢ N y).card := card_filter_le ..
        _ ≤ _ := by rw [card_product]; exact Nat.mul_le_mul_right _ (hc y hy)
    _ = d*(cross H O A).card := by rw [Screen.card_cross_eq_sum H hd,mul_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (filter_subset ..))

/-- Every removed edge is in the image of a successful indexed test. Edges
outside the tested stars, in particular edges to marks, are untouched. -/
theorem trim {K : Type*} (H : Ed) (O A : Vs) (c : ℕ → K) :
    ∃ keep ⊆ H, (H \ keep).card ≤ Color.hits (indices H O A) (fun i c' => c' i.2.1 = c' i.2.2) c ∧
      ∀ g ⊆ A, (∀ x ∈ g, ∀ z ∈ g, c x = c z) → ∀ y ∈ O, (nbr keep g y).card ≤ 1 := by
  classical
  let I := (indices H O A).filter fun i => c i.2.1 = c i.2.2
  let bad := I.image fun i => s(i.1,i.2.1)
  let keep := H \ bad
  refine ⟨keep,sdiff_subset,?_,?_⟩
  · have hsub : H \ keep ⊆ bad := by
      intro e he
      by_contra hn; exact (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩)
    rw [Color.hits_eq_card_filter]
    exact (card_le_card hsub).trans card_image_le
  · intro g hg hmono y hy
    apply card_le_one.mpr
    intro x hx z hz
    by_contra hn
    obtain ⟨hxg,hxe⟩ := mem_filter.mp hx
    obtain ⟨hzg,hze⟩ := mem_filter.mp hz
    have hi : (y,x,z) ∈ indices H O A := mem_indices.mpr ⟨hy,
      mem_filter.mpr ⟨hg hxg,(mem_sdiff.mp hxe).1⟩,mem_filter.mpr ⟨hg hzg,(mem_sdiff.mp hze).1⟩,hn⟩
    exact (mem_sdiff.mp hxe).2 (mem_image.mpr ⟨(y,x,z),mem_filter.mpr ⟨hi,hmono x hxg z hzg⟩,rfl⟩)

end EG.Branch
