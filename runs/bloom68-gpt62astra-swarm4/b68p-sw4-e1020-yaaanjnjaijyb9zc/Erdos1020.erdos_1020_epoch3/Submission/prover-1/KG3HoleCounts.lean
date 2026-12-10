import Submission.KG3HoleFlags
import Submission.KG3HoleMoments

/-! # Counting completions of one or two rows of a flag -/
namespace K3Flags.Hole
open Finset
noncomputable section
variable {n r : ℕ}

lemma rows_one (s : Finset (Fin n)) : rows s (fun _ : Slice n r ↦ 1) = (s.card.choose r : ℝ) := by
  classical
  have he : ((univ : Finset (Fin n)).powersetCard r).filter (· ⊆ s) = s.powersetCard r := by
    ext A
    simp [mem_powersetCard, and_comm]
  rw [rows, sum_coe_sort _ (fun A ↦ if A ⊆ s then (1 : ℝ) else 0), sum_boole, he, card_powersetCard]

/-- Once two allowed disjoint rows are chosen, the third is any `r`-subset
of the allowed set minus their union. -/
lemma weight_sum (s : Finset (Fin n)) (A B : Slice n r) :
    (∑ C, weight s A B C) = if A.val ⊆ s ∧ B.val ⊆ s ∧ Disjoint A.val B.val then
      ((s.card - 2*r).choose r : ℝ) else 0 := by
  classical
  by_cases hab : A.val ⊆ s ∧ B.val ⊆ s ∧ Disjoint A.val B.val
  · rw [if_pos hab]
    obtain ⟨ha,hb,hd⟩ := hab
    calc
      _ = rows (s \ (A.val ∪ B.val)) (fun _ : Slice n r ↦ 1) := by
        refine sum_congr rfl fun C _ ↦ ?_
        have he : Valid s A B C ↔ C.val ⊆ s \ (A.val ∪ B.val) := by
          simp only [Valid, ha, hb, hd, true_and, subset_sdiff, disjoint_union_right]
          rw [disjoint_comm (a := C.val) (b := A.val), disjoint_comm (a := C.val) (b := B.val)]
        by_cases h : Valid s A B C
        · simp [weight, h, he.mp h]
        · simp [weight, h, mt he.mpr h]
      _ = _ := by rw [rows_one, card_sdiff_of_subset (union_subset ha hb), card_union_of_disjoint hd,
                        slice_card, slice_card, two_mul]
  · rw [if_neg hab]
    refine sum_eq_zero fun C _ ↦ ?_
    have hn : ¬Valid s A B C := fun h ↦ hab ⟨h.1, h.2.1, h.2.2.2.1⟩
    simp [weight, hn]

lemma flags_pair (s : Finset (Fin n)) (f : Slice n r → Slice n r → ℝ) :
    flags s (fun A B _ ↦ f A B) = ((s.card - 2*r).choose r : ℝ) * pairs s f := by
  unfold flags pairs
  simp only [mul_sum]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  rw [← sum_mul, weight_sum]
  split <;> simp

lemma pairs_first (s : Finset (Fin n)) (f : Slice n r → ℝ) :
    pairs s (fun A _ ↦ f A) = ((s.card - r).choose r : ℝ) * rows s f := by
  classical
  unfold pairs rows
  rw [mul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases ha : A.val ⊆ s
  · rw [if_pos ha]
    calc
      _ = rows (s \ A.val) (fun _ : Slice n r ↦ 1) * f A := by
        unfold rows
        rw [sum_mul]
        refine sum_congr rfl fun B _ ↦ ?_
        have he : A.val ⊆ s ∧ B.val ⊆ s ∧ Disjoint A.val B.val ↔ B.val ⊆ s \ A.val := by
          simp only [ha, true_and, subset_sdiff, disjoint_comm (a := B.val) (b := A.val)]
        rw [ite_mul, one_mul, zero_mul]
        by_cases h : B.val ⊆ s \ A.val
        · rw [if_pos h, if_pos (he.mpr h)]
        · rw [if_neg h, if_neg (mt he.mp h)]
      _ = _ := by rw [rows_one, card_sdiff_of_subset ha, slice_card]
  · simp [ha]

/-- The other two rows can be filled with the product of the two binomial counts. -/
lemma flags_first (s : Finset (Fin n)) (f : Slice n r → ℝ) :
    flags s (fun A _ _ ↦ f A) = ((s.card - 2*r).choose r : ℝ) *
      (((s.card - r).choose r : ℝ) * rows s f) := by rw [flags_pair, pairs_first]

end
end K3Flags.Hole
