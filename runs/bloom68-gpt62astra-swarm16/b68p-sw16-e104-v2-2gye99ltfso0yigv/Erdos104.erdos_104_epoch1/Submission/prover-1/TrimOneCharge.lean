import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! TrimOneCharge. -/

namespace Erdos104.TrimOneCharge

open Finset

variable {α ι β : Type*}

private lemma sum_cards_le [DecidableEq α] {U : Finset α} {G : Finset ι} {T : ι → Finset α}
    (hsub : ∀ i ∈ G, T i ⊆ U) (h : ∀ p ∈ U, (G.filter (fun i => p ∈ T i)).card ≤ 2) :
    ∑ i ∈ G, (T i).card ≤ 2 * U.card := by
  calc
    _ = ∑ p ∈ U, (G.filter (fun i => p ∈ T i)).card := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hsub i hi)]
    _ ≤ ∑ _p ∈ U, 2 := sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

private lemma heavy_row [DecidableEq β] (f : α → β) (T : Finset α) {K : ℕ}
    (hv : (T.image f).card ≤ K) (hh : 2*K ≤ T.card) :
    T.card^2 ≤ 2*K * ∑ b ∈ T.image f, (T.filter (fun x => f x = b)).offDiag.card := by
  let F (b : β) := T.filter (fun x => f x = b)
  have ht : T.card = ∑ b ∈ T.image f, (F b).card := card_eq_sum_card_image f T
  have cs : T.card^2 ≤ (T.image f).card * ∑ b ∈ T.image f, (F b).card^2 := by
    rw [ht]
    exact sq_sum_le_card_mul_sum_sq
  have hs := cs.trans (Nat.mul_le_mul_right _ hv)
  have split (b) : (F b).card^2 = (F b).card + (F b).offDiag.card := by
    rw [offDiag_card, sq, Nat.add_sub_of_le (Nat.le_mul_self _)]
  simp_rw [split] at hs
  rw [sum_add_distrib, ← ht] at hs
  change T.card^2 ≤ 2*K * ∑ b ∈ T.image f, (F b).offDiag.card
  nlinarith only [hs, Nat.mul_le_mul_right T.card hh]

theorem heavy_bound [DecidableEq α] [DecidableEq β]
    (X : Finset α) (Q : Finset ι) (f : α → β) (S : ι → Finset α) {r K n : ℕ}
    (hsize : X.card ≤ n) (hsub : ∀ i ∈ Q, S i ⊆ X)
    (hcap : ∀ b, r^2 * (X.filter (fun x => f x = b)).card ≤ n)
    (hvisit : ∀ i ∈ Q, ((S i).image f).card ≤ K)
    (hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (Q.filter (fun i => x ∈ S i ∧ y ∈ S i)).card ≤ 2) :
    r^2 * (∑ i ∈ Q.filter (fun i => 2*K ≤ (S i).card), (S i).card^2) ≤ 4*K*n^2 := by
  let F (T : Finset α) (b : β) := T.filter (fun x => f x = b)
  let G := Q.filter (fun i => 2*K ≤ (S i).card)
  let B := X.image f
  have row (i) (hi : i ∈ G) : (S i).card^2 ≤ 2*K * ∑ b ∈ B, (F (S i) b).offDiag.card := by
    obtain ⟨hiQ, hh⟩ := mem_filter.mp hi
    exact (heavy_row f (S i) (hvisit i hiQ) hh).trans <| Nat.mul_le_mul_left _ <|
      sum_le_sum_of_subset (image_subset_image (hsub i hiQ))
  have col (b) : ∑ i ∈ G, (F (S i) b).offDiag.card ≤ 2 * (F X b).card^2 := calc
    _ ≤ 2 * (F X b).offDiag.card := by
      apply sum_cards_le (fun i hi => offDiag_mono (filter_subset_filter _ (hsub i (mem_filter.mp hi).1)))
      intro p hp
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hp
      apply le_trans _ (hpair _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1 hne)
      apply card_le_card
      intro i hi
      obtain ⟨hiG, hp⟩ := mem_filter.mp hi
      obtain ⟨hxi, hyi, _⟩ := mem_offDiag.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hiG).1, (mem_filter.mp hxi).1, (mem_filter.mp hyi).1⟩
    _ ≤ _ := Nat.mul_le_mul_left _ (by rw [offDiag_card, sq]; exact Nat.sub_le ..)
  have budget : r^2 * ∑ b ∈ B, (F X b).card^2 ≤ n^2 := calc
    _ = ∑ b ∈ B, (r^2 * (F X b).card) * (F X b).card := by simp [mul_sum, sq, Nat.mul_assoc]
    _ ≤ ∑ b ∈ B, n * (F X b).card := sum_le_sum fun b _ => Nat.mul_le_mul_right _ (hcap b)
    _ = n * X.card := by rw [← mul_sum, card_eq_sum_card_image f X]
    _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ hsize
  calc
    _ ≤ r^2 * (2*K * ∑ i ∈ G, ∑ b ∈ B, (F (S i) b).offDiag.card) :=
      Nat.mul_le_mul_left _ (by rw [mul_sum]; exact sum_le_sum row)
    _ = 2*K * (r^2 * ∑ b ∈ B, ∑ i ∈ G, (F (S i) b).offDiag.card) := by rw [sum_comm]; ring
    _ ≤ 2*K * (r^2 * ∑ b ∈ B, 2 * (F X b).card^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (sum_le_sum fun b _ => col b))
    _ = 4*K * (r^2 * ∑ b ∈ B, (F X b).card^2) := by rw [← mul_sum]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ budget

end Erdos104.TrimOneCharge
