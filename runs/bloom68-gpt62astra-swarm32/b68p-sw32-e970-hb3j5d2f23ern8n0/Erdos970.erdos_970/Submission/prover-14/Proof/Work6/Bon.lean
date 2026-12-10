import Submission.Proof.Work6.Defs

/-! # Weighted inclusion–exclusion on one sieve block -/
namespace LocalBrun6
open Finset

private lemma bonAux (n r : ℕ) :
    |(if n = 0 then (1:ℝ) else 0) - ∑ j ∈ range r, (-1:ℝ)^j * n.choose j| ≤ n.choose r := by
  cases r with
  | zero => simp; split_ifs <;> norm_num
  | succ r =>
    cases n with
    | zero =>
      simp only [if_true, Nat.choose_zero_succ, Nat.cast_zero]
      rw [sum_range_succ']; simp
    | succ n =>
      have he : (∑ j ∈ range (r + 1), (-1:ℝ)^j * (n+1).choose j) = (-1:ℝ)^r*n.choose r := by
        exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=r))
      rw [he, if_neg (Nat.succ_ne_zero n), zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.choose_succ_succ]
      push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (n.choose (r+1))]

private lemma sum_powersetCard_subsets (B H : Finset ℕ) (j : ℕ) :
    (∑ J ∈ B.powersetCard j, if J ⊆ H then (1:ℝ) else 0) = (B ∩ H).card.choose j := by
  rw [sum_boole, ← card_powersetCard]
  congr 2
  ext J
  simp [subset_inter_iff, and_assoc, and_comm]

/-- Bonferroni truncation error is bounded by the next layer, for all weights nonnegative on `T`. -/
lemma bonCounts {X : Type*} (T : Finset X) (w : X → ℝ) (H : X → Finset ℕ)
    (hw : ∀ t ∈ T, 0 ≤ w t) (P B U : Finset ℕ) (r : ℕ) :
    |count T w H (P ∪ B) U - psum r B (fun J ↦ count T w H P (U ∪ J))| ≤
      ∑ J ∈ B.powersetCard r, count T w H P (U ∪ J) := by
  classical
  let v (t : X) : ℝ := if Disjoint P (H t) ∧ U ⊆ H t then w t else 0
  have sumC (j : ℕ) : (∑ J ∈ B.powersetCard j, count T w H P (U ∪ J)) =
      ∑ t ∈ T, v t * (B ∩ H t).card.choose j := by
    simp only [count, sum_comm (s := B.powersetCard j)]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← sum_powersetCard_subsets, mul_sum]; refine sum_congr rfl fun J _ ↦ ?_
    dsimp [v]; split_ifs <;> grind [union_subset_iff]
  have mainC : count T w H (P ∪ B) U =
      ∑ t ∈ T, v t * (if (B ∩ H t).card = 0 then 1 else 0) := by
    unfold count; apply sum_congr rfl; intro t _
    simp only [card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_union_left]
    dsimp [v]; split_ifs <;> grind
  rw [mainC, psum]; simp_rw [sumC, mul_sum]; rw [sum_comm (s := range r), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun t ht ↦ ?_
  have hv : 0 ≤ v t := by dsimp [v]; split_ifs; exacts [hw t ht, le_rfl]
  simp_rw [mul_left_comm _ (v t)]
  rw [← mul_sum, ← mul_sub, abs_mul, abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (bonAux _ _) hv

end LocalBrun6
