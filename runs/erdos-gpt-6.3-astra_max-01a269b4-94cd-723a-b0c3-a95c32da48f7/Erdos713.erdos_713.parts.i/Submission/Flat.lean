import Submission.Calculus

/-!
# Families attaining the dimension bound

If the dimension of an image attains the sum of the singleton bounds,
then every subfamily attains the corresponding bound as well.
-/
namespace EP713
open Finset
open scoped Classical

variable {V I : Type} {d : Finset V → ℝ} {J : Finset I} {f : I → V} {w : ℝ}

lemma IsDim.image_le (D : IsDim d) (J : Finset I) (f : I → V) (hw : ∀ i ∈ J, d {f i} ≤ w) :
    d (J.image f) ≤ (J.card:ℝ) * w := by
  induction J using Finset.induction_on with
  | empty => simp [D.empty]
  | @insert i J hi ih =>
    rw [image_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm]
    exact (D.add1 _ _).trans (add_le_add (hw i (mem_insert_self _ _))
      (ih (fun j hj => hw j (mem_insert_of_mem hj))))

structure Flat (d : Finset V → ℝ) (J : Finset I) (f : I → V) (w : ℝ) : Prop where
  upper : ∀ i ∈ J, d {f i} ≤ w
  full : d (J.image f) = (J.card:ℝ) * w

lemma Flat.sub (h : Flat d J f w) (D : IsDim d) {K : Finset I} (hk : K ⊆ J) : Flat d K f w := by
  have hu : ∀ i ∈ K, d {f i} ≤ w := fun i hi => h.upper i (hk hi)
  refine ⟨hu, le_antisymm (D.image_le K f hu) ?_⟩
  have hc := D.image_le (J \ K) f (fun i hi => h.upper i (mem_sdiff.mp hi).1)
  have hs := D.sub ((J \ K).image f) (K.image f)
  rw [← image_union, sdiff_union_of_subset hk, h.full, ← card_sdiff_add_card_eq_card hk,
    Nat.cast_add, add_mul] at hs
  exact le_of_add_le_add_left (hs.trans (add_le_add hc le_rfl))

lemma Flat.single (h : Flat d J f w) (D : IsDim d) {i : I} (hi : i ∈ J) : d {f i} = w := by
  simpa using (h.sub D (singleton_subset_iff.mpr hi)).full

lemma Flat.pair (h : Flat d J f w) (D : IsDim d) {i j : I} (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    d {f i,f j} = 2*w := by
  have hs : {i,j} ⊆ J := by simp [insert_subset_iff, hi, hj]
  simpa [card_pair hne] using (h.sub D hs).full

lemma Flat.inj (h : Flat d J f w) (D : IsDim d) (hw : 0 < w) {i j : I} (hi : i ∈ J) (hj : j ∈ J)
    (e : f i = f j) : i = j := by
  by_contra hij
  have hp := h.pair D hi hj hij
  rw [e, insert_eq_of_mem (mem_singleton_self _), h.single D hj] at hp
  linarith only [hw, hp]

lemma Flat.four (h : Flat d J f w) (D : IsDim d) {i j k l : I}
    (hi : i ∈ J) (hj : j ∈ J) (hk : k ∈ J) (hl : l ∈ J) (h1 : i ≠ j) (h2 : i ≠ k)
    (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    d {f i,f j,f k,f l} = 4*w := by
  have hs : {i,j,k,l} ⊆ J := by simp [insert_subset_iff, hi, hj, hk, hl]
  have hc : ({i,j,k,l} : Finset I).card = 4 := by
    simp [h1, h2, h3, h4, h5, h6]
  simpa [hc] using (h.sub D hs).full

lemma Flat.fresh (h : Flat d J f w) (D : IsDim d) {i : I} (hi : i ∈ J) :
    relD d ((J.erase i).image f) {f i} = w := by
  rw [relD, singleton_union, ← image_insert, insert_erase hi, h.full,
    (h.sub D (erase_subset i J)).full, ← card_erase_add_one hi, Nat.cast_add, Nat.cast_one,
    add_mul, one_mul, add_sub_cancel_left]

end EP713
