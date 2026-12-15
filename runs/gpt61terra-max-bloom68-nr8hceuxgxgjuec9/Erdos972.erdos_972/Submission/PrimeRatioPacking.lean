import Submission.PrimeLogBridge

/-!
# Odd-cycle occupancy bounds

In a block of `2h+1` integers, forbidden differences `h` and `h+1`
force at most `h` occupied positions.  The weighted form applies this to
successive blocks and retains no asymptotic or limiting assumptions.
-/

open scoped BigOperators

namespace Erdos972.PrimeRatioDensity

private def cycleShift (h i : ℕ) : ℕ := if i ≤ h then i + h else i - (h + 1)

private lemma cycleShift_lt {h i : ℕ} (hi : i < 2*h+1) : cycleShift h i < 2*h+1 := by
  unfold cycleShift
  split_ifs <;> omega

private lemma cycleShift_injective_on {h i j : ℕ}
    (hi : i < 2*h+1) (hj : j < 2*h+1)
    (heq : cycleShift h i = cycleShift h j) : i = j := by
  unfold cycleShift at heq
  split_ifs at heq <;> omega

/-- Finite odd-cycle packing: at most `h` vertices are occupied. -/
theorem no_two_consecutive_gaps_block (h : ℕ) (s : Finset ℕ)
    (hs : s ⊆ Finset.range (2*h+1))
    (havoid : ∀ i ∈ s, ∀ j ∈ s, ¬ (j = i+h ∨ j = i+(h+1))) : s.card ≤ h := by
  let t : Finset ℕ := s.image (cycleShift h)
  have htSub : t ⊆ Finset.range (2*h+1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (cycleShift_lt (Finset.mem_range.mp (hs hy)))
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx'
    by_cases hys : y ≤ h
    · have hsft : cycleShift h y = y+h := if_pos hys
      apply havoid y hy x hx
      left
      omega
    · have hsft : cycleShift h y = y-(h+1) := if_neg hys
      apply havoid x hx y hy
      right
      omega
  have ht : t.card = s.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    exact cycleShift_injective_on (Finset.mem_range.mp (hs hi))
      (Finset.mem_range.mp (hs hj)) heq
  have hc : (s ∪ t).card ≤ (Finset.range (2*h+1)).card :=
    Finset.card_le_card (Finset.union_subset hs htSub)
  rw [Finset.card_union_of_disjoint hdisj, ht, Finset.card_range] at hc
  omega

/-- The total of a nonnegative bounded sequence over one block is at most
`h` times the per-position bound, if the occupied positions avoid both gaps. -/
theorem sum_block_le_of_avoid (h : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hnonneg : ∀ i, 0 ≤ f i) (hbound : ∀ i, f i ≤ M)
    (havoid : ∀ i j, 0 < f i → 0 < f j →
      ¬ (j = i+h ∨ j = i+(h+1))) (offset : ℕ) :
    (∑ i ∈ Finset.range (2*h+1), f (offset+i)) ≤ (h : ℝ) * M := by
  classical
  let s : Finset ℕ := (Finset.range (2*h+1)).filter (fun i => 0 < f (offset+i))
  have hs : s ⊆ Finset.range (2*h+1) := Finset.filter_subset _ _
  have hav : ∀ i ∈ s, ∀ j ∈ s, ¬ (j = i+h ∨ j = i+(h+1)) := by
    intro i hi j hj hgap
    have hfi : 0 < f (offset+i) := (Finset.mem_filter.mp hi).2
    have hfj : 0 < f (offset+j) := (Finset.mem_filter.mp hj).2
    apply havoid (offset+i) (offset+j) hfi hfj
    rcases hgap with heq | heq
    · left; omega
    · right; omega
  have hcard : s.card ≤ h := no_two_consecutive_gaps_block h s hs hav
  have hM : 0 ≤ M := (hnonneg offset).trans (hbound offset)
  have heq : (∑ i ∈ Finset.range (2*h+1), f (offset+i)) =
      ∑ i ∈ s, f (offset+i) := by
    dsimp [s]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hpos : 0 < f (offset+i)
    · simp [hpos]
    · have hz : f (offset+i) = 0 := le_antisymm (not_lt.mp hpos) (hnonneg _)
      simp [hz]
  rw [heq]
  calc
    (∑ i ∈ s, f (offset+i)) ≤ (s.card : ℝ) * M := by
      simpa only [nsmul_eq_mul] using
        Finset.sum_le_card_nsmul s (fun i => f (offset+i)) M (fun i _ => hbound _)
    _ ≤ (h : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hM

/-- The weighted bound for an integral number of full odd-cycle blocks. -/
theorem sum_blocks_le_of_avoid (h : ℕ) (f : ℕ → ℝ) (M : ℝ)
    (hnonneg : ∀ i, 0 ≤ f i) (hbound : ∀ i, f i ≤ M)
    (havoid : ∀ i j, 0 < f i → 0 < f j →
      ¬ (j = i+h ∨ j = i+(h+1))) (m : ℕ) :
    (∑ i ∈ Finset.range (m * (2*h+1)), f i) ≤ (m : ℝ) * (h : ℝ) * M := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have hb := sum_block_le_of_avoid h f M hnonneg hbound havoid (m * (2*h+1))
    calc
      (∑ i ∈ Finset.range (m * (2*h+1)), f i) +
          (∑ i ∈ Finset.range (2*h+1), f (m * (2*h+1)+i)) ≤
            (m : ℝ) * (h : ℝ) * M + (h : ℝ) * M := add_le_add ih hb
      _ = (↑(m+1) : ℝ) * (h : ℝ) * M := by push_cast; ring

#print axioms no_two_consecutive_gaps_block
#print axioms sum_block_le_of_avoid
#print axioms sum_blocks_le_of_avoid

end Erdos972.PrimeRatioDensity
