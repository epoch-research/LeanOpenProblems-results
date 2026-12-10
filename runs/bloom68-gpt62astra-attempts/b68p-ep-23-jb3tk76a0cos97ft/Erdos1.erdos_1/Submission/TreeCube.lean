import Submission.TreeLin

namespace HeightConstruction.HTree

open Matrix

private theorem sum_leaf {g : Bool} (f : (leaf g).Idx → ℤ) : ∑ i, f i = f () :=
  Fintype.sum_unique (ι := Unit) f

private theorem sum_node {l r : HTree} (f : (node l r).Idx → ℤ) :
    ∑ i, f i = (∑ i, f (Sum.inl i)) + ∑ i, f (Sum.inr i) :=
  Fintype.sum_sum_type _

/-- A nonnegative total and small differences force every leaf charge to be nonnegative. -/
private theorem nonneg_of_diffs (t : HTree) (z : t.Idx → ℤ) (ht : 0 ≤ ∑ i, z i)
    (hd : ∀ i, i ≠ t.star → |t.plain.mulVec z i| ≤ 1) : ∀ i, 0 ≤ z i := by
  induction t with
  | leaf g =>
    intro i
    cases i
    simpa only [sum_leaf] using ht
  | node l r hl hr =>
    let x : l.Idx → ℤ := fun i => z (Sum.inl i)
    let y : r.Idx → ℤ := fun i => z (Sum.inr i)
    have ht' : 0 ≤ (∑ i, x i) + ∑ i, y i := by simpa only [sum_node] using ht
    -- The right star becomes the difference of the two child totals.
    have hdif : |(∑ i, x i) - ∑ i, y i| ≤ 1 := by
      simpa [x, y, mulVec, dotProduct, sum_node, plain, sub_eq_add_neg, Finset.sum_neg_distrib]
        using hd (Sum.inr r.star) Sum.inr_ne_inl
    obtain ⟨hlo, hhi⟩ := abs_le.mp hdif
    rintro (i | i)
    · apply hl x (by omega) _ i
      intro j hj
      have hne : (Sum.inl j : (node l r).Idx) ≠ (node l r).star := by simpa [star] using hj
      simpa [x, mulVec, dotProduct, sum_node, plain, hj] using hd _ hne
    · apply hr y (by omega) _ i
      intro j hj
      simpa [y, mulVec, dotProduct, sum_node, plain, hj] using hd (Sum.inr j) Sum.inr_ne_inl

private theorem one_le_wt (t : HTree) (i : t.Idx) : 1 ≤ t.wt i := by
  induction t with
  | leaf g => cases g <;> simp [wt]
  | node l r hl hr =>
    cases i with
    | inl i => exact hl i
    | inr i => exact hr i

/-- For a nonnegative total, the weighted star allows at most one unit, at a good leaf. -/
private theorem zero_or_good_single (t : HTree) (z : t.Idx → ℤ) (hz : Small (t.weighted.mulVec z))
    (ht : 0 ≤ ∑ i, z i) : z = 0 ∨ ∃ j, t.wt j = 1 ∧ z = Pi.single j 1 := by
  have hn : ∀ i, 0 ≤ z i := nonneg_of_diffs t z ht fun i hi => by
    simpa [weighted, mulVec, updateRow_ne hi] using hz i
  have hsum : (∑ i, t.wt i * z i) ≤ 1 := by
    simpa [weighted, mulVec, dotProduct] using (abs_le.mp (hz t.star)).2
  have hle (i : t.Idx) : z i ≤ t.wt i * z i := le_mul_of_one_le_left (hn i) (one_le_wt t i)
  have hnn (i : t.Idx) : 0 ≤ t.wt i * z i := (hn i).trans (hle i)
  by_cases hzero : z = 0
  · exact Or.inl hzero
  right
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := Function.ne_iff.mp hzero
  have hjle := (Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)).trans hsum
  have hj1 : z j = 1 := le_antisymm ((hle j).trans hjle) (by have := hn j; omega)
  have hw : t.wt j = 1 := le_antisymm (by simpa [hj1] using hjle) (one_le_wt t j)
  refine ⟨j, hw, funext fun i => ?_⟩
  by_cases hij : i = j
  · subst i; simpa using hj1
  · have hpair := (Finset.add_le_sum (fun k _ => hnn k)
        (Finset.mem_univ i) (Finset.mem_univ j) hij).trans hsum
    rw [hw, hj1, mul_one] at hpair
    rw [Pi.single_eq_of_ne hij]
    exact le_antisymm (by linarith only [hle i, hpair]) (hn i)

private theorem plain_star_entry (t : HTree) (j : t.Idx) : t.plain t.star j = 1 := by
  cases t <;> simp [plain, star]

private theorem sum_column_inl (l r : HTree) (j : l.Idx) :
    (∑ i, (node l r).plain i (Sum.inl j)) = (∑ i, l.plain i j) + 1 := by
  have hl (i : l.Idx) : (node l r).plain (Sum.inl i) (Sum.inl j) = l.plain i j := by
    by_cases hi : i = l.star
    · subst i; simp [plain, plain_star_entry]
    · simp [plain, hi]
  have hr (i : r.Idx) : (node l r).plain (Sum.inr i) (Sum.inl j) =
      (if i = r.star then 1 else 0) := by
    by_cases hi : i = r.star <;> simp [plain, hi]
  simp [sum_node, hl, hr]

private theorem sum_column_inr (l r : HTree) (j : r.Idx) :
    (∑ i, (node l r).plain i (Sum.inr j)) = (∑ i, r.plain i j) - 1 := by
  -- The right star changes from 1 to -1, and the new root star contributes 1.
  have hr (i : r.Idx) : (node l r).plain (Sum.inr i) (Sum.inr j) =
      r.plain i j - (if i = r.star then 2 else 0) := by
    by_cases hi : i = r.star
    · subst i; simp [plain, plain_star_entry]
    · simp [plain, hi]
  have hl (i : l.Idx) : (node l r).plain (Sum.inl i) (Sum.inr j) =
      (if i = l.star then 1 else 0) := by
    by_cases hi : i = l.star <;> simp [plain, hi]
  simp [sum_node, hl, hr, Finset.sum_sub_distrib]
  omega

/-- Starting at `h`, the plain column sum with its initial 1 replaced by `h`
records the final path height. At a good leaf its absolute value is `d`. -/
private theorem safe_plain_column (t : HTree) (d : ℕ) (h : ℤ) (hs : t.Safe d h)
    (j : t.Idx) (hj : t.wt j = 1) : |(∑ i, t.plain i j) + h - 1| = (d : ℤ) := by
  induction t generalizing h with
  | leaf g =>
    have hg : g = true := by cases g <;> simp_all [wt]
    rw [sum_leaf]
    simpa [plain, add_comm] using hs hg
  | node l r hl hr =>
    cases j with
    | inl j =>
      rw [sum_column_inl]
      convert hl (h + 1) hs.1 j hj using 2
      ring
    | inr j =>
      rw [sum_column_inr]
      convert hr (h - 1) hs.2 j hj using 2
      ring

private theorem weighted_col_of_good (t : HTree) (j : t.Idx) (hj : t.wt j = 1) :
    t.weighted.col j = t.plain.col j := by
  funext i
  by_cases hi : i = t.star
  · subst i; simp [weighted, col_apply, hj, plain_star_entry]
  · simp [weighted, col_apply, updateRow_ne hi]

/-- A small image of a nonzero integer charge has total of absolute value `d`. -/
theorem weighted_protected (t : HTree) (d : ℕ) (hs : t.Safe d 1) (z : t.Idx → ℤ)
    (hz : Small (t.weighted.mulVec z)) : z = 0 ∨ |∑ i, t.weighted.mulVec z i| = (d : ℤ) := by
  have pos (v : t.Idx → ℤ) (hv : Small (t.weighted.mulVec v)) (ht : 0 ≤ ∑ i, v i) :
      v = 0 ∨ |∑ i, t.weighted.mulVec v i| = (d : ℤ) := by
    rcases zero_or_good_single t v hv ht with hzero | ⟨j, hj, rfl⟩
    · exact Or.inl hzero
    · right
      rw [mulVec_single_one, weighted_col_of_good t j hj]
      simpa [col_apply] using safe_plain_column t d 1 hs j hj
  rcases le_total 0 (∑ i, z i) with ht | ht
  · exact pos z hz ht
  · have hz' : Small (t.weighted.mulVec (-z)) := by
      intro i
      simpa [mulVec_neg] using hz i
    have ht' : 0 ≤ ∑ i, (-z) i := by simpa [Finset.sum_neg_distrib] using ht
    simpa [mulVec_neg, Finset.sum_neg_distrib] using pos (-z) hz' ht'

end HeightConstruction.HTree
