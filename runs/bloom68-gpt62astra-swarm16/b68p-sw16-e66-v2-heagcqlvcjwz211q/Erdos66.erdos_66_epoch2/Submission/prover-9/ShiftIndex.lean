import FormalConjecturesUtil

/-! # Grouping a square of shifts by the sum of its indices -/

namespace Erdos66.ShiftSmooth

open Finset

/-- First indices of pairs `(l, l')` from `range J` with `l + l' = k`. -/
def shiftRange (J k : ℕ) : Finset ℕ :=
  (range J).filter (fun l => k - l < J ∧ l ≤ k)

@[simp] lemma mem_shiftRange {J k l : ℕ} :
    l ∈ shiftRange J k ↔ l < J ∧ l ≤ k ∧ k - l < J := by
  simp [shiftRange, and_comm]

lemma shiftRange_eq_Ico (J k : ℕ) :
    shiftRange J k = Ico (k + 1 - J) (min J (k + 1)) := by
  ext l
  rw [mem_shiftRange, mem_Ico, lt_min_iff]
  omega

lemma card_shiftRange_le (J k : ℕ) : (shiftRange J k).card ≤ J := by
  simpa only [shiftRange, card_range] using
    card_filter_le (range J) (fun l => k - l < J ∧ l ≤ k)

/-- Group a kernel depending on the total shift and the first index. -/
lemma sum_sum_add_eq_sum_shiftRange {M : Type*} [AddCommMonoid M] (J : ℕ) (h : ℕ → ℕ → M) :
    ∑ l ∈ range J, ∑ l' ∈ range J, h (l + l') l =
      ∑ k ∈ range (2 * J), ∑ l ∈ shiftRange J k, h k l := by
  calc
    _ = ∑ l ∈ range J, ∑ k ∈ Ico l (l + J), h k l := by
      refine sum_congr rfl fun l _ => ?_
      simp [sum_Ico_eq_sum_range]
    _ = _ := by
      refine sum_comm' (f := fun l k => h k l) fun l k => ?_
      simp only [mem_range, mem_Ico, mem_shiftRange]
      omega

/-- Reindex a square double sum along the diagonals `l + l' = k`. -/
lemma sum_sum_eq_sum_shiftRange {M : Type*} [AddCommMonoid M] (J : ℕ) (f : ℕ → ℕ → M) :
    ∑ l ∈ range J, ∑ l' ∈ range J, f l l' =
      ∑ k ∈ range (2 * J), ∑ l ∈ shiftRange J k, f l (k - l) := by
  simpa using sum_sum_add_eq_sum_shiftRange J (fun k l => f l (k - l))

/-- The diagonals together contain all `J ^ 2` ordered pairs. -/
lemma sum_card_shiftRange_eq_sq (J : ℕ) :
    ∑ k ∈ range (2 * J), (shiftRange J k).card = J ^ 2 := by
  simpa [sq] using (sum_sum_eq_sum_shiftRange J (fun _ _ => (1 : ℕ))).symm

end Erdos66.ShiftSmooth
