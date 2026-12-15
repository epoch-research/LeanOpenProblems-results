import Submission.Harness
/-! Combine the exceptional sets over levels into a single mask. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {I : Finset SP} {l h a : ℕ}

/-- The sizes are proportional to the lengths on the logarithmic scale.
A mask from one level does not change within blocks at lower levels. -/
theorem combine_masks (hh : 100 ≤ h) (ha : a ≤ 2^h)
    (U : ℕ → ℕ → Finset SP)
    (hst : ∀ r < a, ∀ t, ∀ s ∈ blk (2^r) t, U r s = U r t)
    (hU : ∀ r < a, ∀ t ∈ times l, ((U r t).card:ℝ) ≤ I.card * E ((r:ℤ)-a-200*h)) :
    ∃ M : Mask, sparse I l M (E (-100*(h:ℤ))) ∧ regular I l M (2^a) ∧
      ∀ r < a, ∀ t, ∀ i ∈ U r t, M i t = true := by
  let M : Mask := fun i t ↦ decide (i ∈ (range a).biUnion fun r ↦ U r t)
  have hm (i : SP) (t : ℕ) : M i t = true ↔ i ∈ (range a).biUnion (fun r ↦ U r t) :=
    decide_eq_true_iff
  -- A uniform bound for a union over any subfamily of the levels.
  have bound (S : Finset ℕ) (hS : S ⊆ range a) (V : ℕ → Finset SP)
      {T : Finset SP} (hT : T ⊆ S.biUnion V) (B : ℝ) (hB : 0 ≤ B)
      (hV : ∀ r ∈ S, ((V r).card:ℝ) ≤ B) : (T.card:ℝ) ≤ E h * B := by
    have hc : S.card ≤ 2^h := (card_le_card hS).trans (by rw [card_range]; exact ha)
    calc
      (T.card:ℝ) ≤ ∑ r ∈ S, ((V r).card:ℝ) := by
        exact_mod_cast (card_le_card hT).trans card_biUnion_le
      _ ≤ S.card * B := by simpa using sum_le_card_nsmul S (fun r ↦ ((V r).card:ℝ)) B hV
      _ ≤ _ := mul_le_mul_of_nonneg_right (nat_E hc) hB
  refine ⟨M, ?_, ?_, fun r hr t i hi ↦ (hm i t).mpr (mem_biUnion.mpr ⟨r, mem_range.mpr hr, hi⟩)⟩
  · intro t ht
    calc
      _ ≤ E h * (I.card * E (-200*(h:ℤ))) := by
        refine bound (range a) (Subset.refl _) (fun r ↦ U r t)
          (fun i hi ↦ (hm i t).mp (mem_filter.mp hi).2) _ (by positivity) ?_
        intro r hr
        have hra := mem_range.mp hr
        exact (hU r hra t ht).trans (mul_le_mul_of_nonneg_left (order_E (by omega)) (Nat.cast_nonneg _))
      _ ≤ _ := by
        rw [mul_left_comm, E_mul]
        exact mul_le_mul_of_nonneg_left (order_E (by omega)) (Nat.cast_nonneg _)
  · intro u hu t ht s hs
    -- Levels with u ≤ 2^r have the same exceptional set at the two times.
    let S := (range a).filter fun r ↦ 2^r < u
    have hc : (I.filter fun i ↦ M i s ≠ M i t) ⊆ S.biUnion (fun r ↦ U r s ∪ U r t) := by
      intro i hi
      by_contra hn
      apply (mem_filter.mp hi).2
      simp only [M, decide_eq_decide, mem_biUnion, mem_range]
      refine exists_congr fun r ↦ and_congr_right fun hr ↦ ?_
      by_cases hru : 2^r < u
      · have hnot : i ∉ U r s ∪ U r t := fun him ↦
          hn (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_range.mpr hr, hru⟩, him⟩)
        rw [mem_union, not_or] at hnot
        exact iff_of_false hnot.1 hnot.2
      · rw [hst r hr t s (blk_sub (le_of_not_gt hru) (self_blk _ _) hs)]
    have piece (r : ℕ) (hr : r ∈ S) (v : ℕ) (hv : v ∈ times l) :
        ((U r v).card:ℝ) ≤ I.card * (u:ℝ) * E (-(a:ℤ)-200*h) := by
      obtain ⟨hra, hru⟩ := mem_filter.mp hr
      refine (hU r (mem_range.mp hra) v hv).trans ?_
      rw [show (r:ℤ)-a-200*h = r + (-(a:ℤ)-200*h) by omega, ← E_mul, ← mul_assoc, ← E_natCast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hru.le) (Nat.cast_nonneg _)) (E_nonneg _)
    have both (r : ℕ) (hr : r ∈ S) :
        ((U r s ∪ U r t).card:ℝ) ≤ I.card * (u:ℝ) * E (-(a:ℤ)-200*h+1) := by
      rw [← E_add, mul_add]
      refine le_trans ?_ (add_le_add (piece r hr s (blk_times hu ht hs)) (piece r hr t ht))
      exact_mod_cast card_union_le (U r s) (U r t)
    have hb := bound S (filter_subset _ _) (fun r ↦ U r s ∪ U r t) hc _ (by positivity) both
    rw [E_natCast]
    refine (mul_le_mul_of_nonneg_right hb (E_nonneg a)).trans ?_
    rw [mul_left_comm (E h), mul_assoc _ _ (E a), E_mul, E_mul]
    exact (mul_le_of_le_one_right (by positivity) (E_le_one (by omega))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))

end Moat
