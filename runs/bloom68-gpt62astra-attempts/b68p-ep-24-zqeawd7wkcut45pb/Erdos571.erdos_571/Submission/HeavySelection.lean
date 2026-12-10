import Submission.Interfaces
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Integer-density averaging: trim sparse terminals, then keep common rich terminals
while selecting distinct wing vertices. The objects being counted may be paths of
arbitrary multiplicity at a terminal. -/

namespace E571.Heavy
noncomputable section
open Finset
open scoped Classical

variable {W α : Type}

/-- Discarding low-density columns costs at most half of the required count. -/
theorem trim_columns (X Y : Finset W) (N : W → Finset W) (a b q : ℕ)
    (hb : 0 < b) (hub : X.card * Y.card ≤ b*q)
    (hmany : q < a * ∑ y ∈ Y, (N y).card) :
    let D := (2*a)*b
    let A := Y.filter fun y => X.card ≤ D * (N y).card
    q < (2*a) * ∑ y ∈ A, (N y).card := by
  classical
  intro D A
  let B := Y \ A
  have hsplit : (∑ y ∈ B, (N y).card) + (∑ y ∈ A, (N y).card) = ∑ y ∈ Y, (N y).card :=
    sum_sdiff (filter_subset ..)
  have hsmall : D * (∑ y ∈ B, (N y).card) ≤ b*q := calc
    _ = ∑ y ∈ B, D * (N y).card := mul_sum ..
    _ ≤ ∑ _y ∈ B, X.card := by
      apply sum_le_sum; intro y hy
      obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
      exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hy,h⟩)).le
    _ = X.card * B.card := by simp [mul_comm]
    _ ≤ X.card * Y.card := Nat.mul_le_mul_left _ (card_le_card sdiff_subset)
    _ ≤ _ := hub
  have hbudget : (2*a) * (∑ y ∈ B, (N y).card) ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hb
    simpa only [D, mul_assoc, mul_left_comm, mul_comm] using hsmall
  rw [← hsplit, Nat.mul_add] at hmany
  rw [Nat.mul_assoc, two_mul] at hbudget ⊢
  omega

/-- Count incidences from both sides to find a single wing vertex whose filter
has at least a `1/b` fraction of the objects. -/
private theorem average (U : Finset W) (Q : Finset α) (R : W → α → Prop) (b : ℕ)
    (hu : U.Nonempty) (hd : ∀ p ∈ Q, U.card ≤ b * (U.filter (R · p)).card) :
    ∃ x ∈ U, Q.card ≤ b * (Q.filter (R x)).card := by
  classical
  apply exists_le_of_sum_le hu
  calc
    (∑ _x ∈ U, Q.card) = ∑ _p ∈ Q, U.card := by simp [mul_comm]
    _ ≤ ∑ p ∈ Q, b * (U.filter (R · p)).card := sum_le_sum hd
    _ = b * ∑ p ∈ Q, (U.filter (R · p)).card := (mul_sum ..).symm
    _ = b * ∑ x ∈ U, (Q.filter (R x)).card := by
      exact congrArg (b * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R (s := U) (t := Q)).symm
    _ = _ := mul_sum ..

/-- Select an `r`-set of distinct wing vertices before peeling. Every object
left in `Q` is rich to the entire selected wing. -/
theorem select_wing (X : Finset W) (S : Finset α) (R : W → α → Prop) (D : ℕ) (hD : 0 < D)
    (hd : ∀ p ∈ S, X.card ≤ D * (X.filter (R · p)).card) (r : ℕ)
    (hX : (2*D)*r ≤ X.card) :
    ∃ H ⊆ X, H.card = r ∧ ∃ Q ⊆ S, S.card ≤ (2*D)^r * Q.card ∧ ∀ x ∈ H, ∀ p ∈ Q, R x p := by
  classical
  induction r with
  | zero => exact ⟨∅,empty_subset _,by simp,S,Subset.rfl,by simp,by simp⟩
  | succ r ih =>
    obtain ⟨H,hHX,hHr,Q,hQS,hsize,hrich⟩ := ih
      ((Nat.mul_le_mul_left _ (Nat.le_succ r)).trans hX)
    let U := X \ H
    have hne : U.Nonempty := by
      apply card_pos.mp
      rw [show U.card = X.card - H.card from card_sdiff_of_subset hHX, hHr]
      have : 1 ≤ 2*D := by omega
      have := Nat.mul_le_mul_right (r+1) this
      omega
    have hU : ∀ p ∈ Q, U.card ≤ (2*D)*(U.filter (R · p)).card := by
      intro p hp
      have hcard : (X.filter (R · p)).card ≤ (U.filter (R · p)).card + r := calc
        _ ≤ ((U.filter (R · p)) ∪ H).card := by
          apply card_le_card; intro x hx
          obtain ⟨hx,hr⟩ := mem_filter.mp hx
          by_cases h : x ∈ H
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,hr⟩)
        _ ≤ _ := by simpa only [hHr] using card_union_le (U.filter (R · p)) H
      have h1 := (hd p (hQS hp)).trans (Nat.mul_le_mul_left D hcard)
      have h2 : (2*D)*r ≤ X.card := (Nat.mul_le_mul_left _ (Nat.le_succ r)).trans hX
      have h3 : U.card ≤ X.card := card_le_card sdiff_subset
      rw [Nat.mul_add] at h1
      rw [Nat.mul_assoc, two_mul] at h2 ⊢
      omega
    obtain ⟨x,hx,hkeep⟩ := average U Q R (2*D) hne hU
    obtain ⟨hxX,hxH⟩ := mem_sdiff.mp hx
    refine ⟨insert x H,insert_subset hxX hHX,by simp [hxH,hHr],Q.filter (R x),
      (filter_subset ..).trans hQS, ?_, ?_⟩
    · exact hsize.trans (by simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_left ((2*D)^r) hkeep)
    · intro v hv p hp
      rcases mem_insert.mp hv with rfl | hv
      · exact (mem_filter.mp hp).2
      · exact hrich v hv p (mem_filter.mp hp).1

end
end E571.Heavy
