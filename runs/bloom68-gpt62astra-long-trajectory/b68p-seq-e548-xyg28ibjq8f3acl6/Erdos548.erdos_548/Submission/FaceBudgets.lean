import Submission.TreeFamilies

/-!
# Partial face budgets and disjoint products

The first- and last-item identities give budgets on any subset of the ground
set by bounding the terms outside that subset. For the product bound, grant
the first resource to the left witness and omit it from the right one.
-/

open Finset

namespace Erdos548.Lists

variable {V : Type} [DecidableEq V]

private theorem miss_le_one (p : Prop) : miss p ≤ 1 := by
  by_cases hp : p <;> simp [miss, hp]

private theorem miss_nonneg (p : Prop) : 0 ≤ miss p := by
  by_cases hp : p <;> simp [miss, hp]

private theorem partition_card {W Q : Finset V} (hQ : Q ⊆ W) :
    ((W \ Q).card : ℚ) + Q.card = W.card := by
  exact_mod_cast Finset.card_sdiff_add_card_eq_card hQ

private theorem receive_bound (D : PrefixLaw V) (W : Finset V) (A : Fam V) (Q : Finset V)
    (hA : Up A) (hQ : Q ⊆ W) :
    ((Q.card : ℚ) + 1) * D.d W A ≤ 1 + ∑ z ∈ Q, D.d (W.erase z) (grant A z) := by
  have hout : (∑ z ∈ W \ Q, D.d (W.erase z) (grant A z)) ≤ ∑ _z ∈ W \ Q, D.d W A :=
    sum_le_sum fun z hz => D.grant_le W A z hA (mem_sdiff.mp hz).1
  rw [sum_const, nsmul_eq_mul] at hout
  have h := D.first W A
  rw [← sum_sdiff hQ, ← partition_card hQ] at h
  linarith only [h, hout, miss_le_one (A ∅)]

private theorem release_bound (D : PrefixLaw V) (W : Finset V) (A : Fam V) (Q : Finset V)
    (hA : Up A) (hQ : Q ⊆ W) :
    (∑ z ∈ Q, D.d (W.erase z) A) ≤ ((Q.card : ℚ) + 1) * D.d W A := by
  have hout : (∑ _z ∈ W \ Q, D.d W A) ≤ ∑ z ∈ W \ Q, D.d (W.erase z) A :=
    sum_le_sum fun z hz => D.le_omit W A z hA (mem_sdiff.mp hz).1
  rw [sum_const, nsmul_eq_mul] at hout
  have h := D.last W A
  rw [← sum_sdiff hQ, ← partition_card hQ] at h
  linarith only [h, hout, miss_nonneg (A W)]

omit [DecidableEq V] in
private theorem box_eq_right {A B : Fam V} (he : A ∅) (hB : Up B) : box A B = B := by
  funext S
  apply propext
  constructor
  · rintro ⟨_, _, Q, hQ, _, _, hBQ⟩
    exact hB hQ hBQ
  · intro hBS
    exact ⟨∅, empty_subset S, S, Subset.rfl, disjoint_empty_left S, he, hBS⟩

/-- On the erased ground, inserting `z` in the left witness preserves disjointness. -/
private theorem grant_left_into_box (A B : Fam V) (W : Finset V) (z : V)
    (S : Finset V) (hS : S ⊆ W.erase z) : box (grant A z) B S → grant (box A B) z S := by
  rintro ⟨P, hP, Q, hQ, hd, ha, hb⟩
  have hzQ : z ∉ Q := fun hz => notMem_erase z W (hS (hQ hz))
  exact ⟨insert z P, insert_subset_insert z hP, Q, hQ.trans (subset_insert z S),
    disjoint_insert_left.mpr ⟨hzQ, hd⟩, ha, hb⟩

private theorem box_bound (D : PrefixLaw V) (W : Finset V) (A B : Fam V) (hB : Up B) :
    D.d W (box A B) ≤ D.d W A + D.d W B := by
  by_cases he : A ∅
  · rw [box_eq_right he hB]
    exact le_add_of_nonneg_left (D.nonneg W A)
  · have hfaces : (∑ z ∈ W, D.d (W.erase z) (grant (box A B) z)) ≤
        ∑ z ∈ W, (D.d (W.erase z) (grant A z) + D.d (W.erase z) B) := by
      refine sum_le_sum fun z hz => ?_
      exact (D.anti _ _ _ (grant_left_into_box A B W z)).trans
        (box_bound D (W.erase z) (grant A z) B hB)
    rw [sum_add_distrib] at hfaces
    refine le_of_mul_le_mul_left (a := (W.card : ℚ) + 1) ?_ (by positivity)
    rw [D.first W (box A B), mul_add, D.first W A, D.last W B]
    linarith only [hfaces, miss_le_one (box A B ∅), miss_nonneg (B W),
      show miss (A ∅) = 1 by simp [miss, he]]
termination_by W.card
decreasing_by exact card_erase_lt_of_mem hz

/-- The partial face budgets and disjoint-witness bound follow from the prefix law. -/
theorem budgets (D : PrefixLaw V) : Budgets D where
  receive := receive_bound D
  release := release_bound D
  split W A B _ hB := box_bound D W A B hB

end Erdos548.Lists
