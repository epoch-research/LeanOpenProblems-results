import Submission.HaarDefs

/-! # Height of a nonzero short output of the padded Haar matrix -/

namespace HaarCube

open Matrix

private theorem sum_leaf (f : Ix 0 → ℤ) : (∑ j, f j) = f () := by
  exact Fintype.sum_unique (ι := Unit) f

private theorem sum_children (b : ℕ) (f : Ix (b + 1) → ℤ) :
    (∑ j, f j) = (∑ j : Ix b, f (.inl j)) + ∑ j : Ix b, f (.inr j) :=
  Fintype.sum_sum_type f

/-- The split rows of `haar`, with a zero in place of the total row. -/
private noncomputable def contrast (b : ℕ) : Matrix (Ix b) (Ix b) ℤ :=
  fun i j => if i = root b then 0 else haar b i j

private theorem left_eq_root (b : ℕ) (i : Ix b) :
    (Sum.inl i : Ix (b + 1)) = root (b + 1) ↔ i = root b :=
  ⟨Sum.inl.inj, congrArg Sum.inl⟩

private theorem contrast_ll (b : ℕ) (i j : Ix b) :
    contrast (b + 1) (.inl i) (.inl j) = contrast b i j := by
  classical
  exact if_congr (left_eq_root b i) rfl rfl

private theorem contrast_lr (b : ℕ) (i j : Ix b) :
    contrast (b + 1) (.inl i) (.inr j) = 0 := by
  unfold contrast
  split
  · rfl
  · rename_i h
    exact if_neg (fun hi => h ((left_eq_root b i).2 hi))

private theorem contrast_rl (b : ℕ) (i j : Ix b) :
    contrast (b + 1) (.inr i) (.inl j) = (if i = root b then 1 else 0) := by
  simp [contrast, root, haar]

private theorem contrast_rr (b : ℕ) (i j : Ix b) :
    contrast (b + 1) (.inr i) (.inr j) = contrast b i j - (if i = root b then 1 else 0) := by
  by_cases h : i = root b <;> simp [contrast, root, haar, h]

private theorem contrast_col_sum (b : ℕ) (j : Ix b) : (∑ i, contrast b i j) = score b j := by
  induction b with
  | zero => rw [sum_leaf]; exact if_pos rfl
  | succ b ih =>
    cases j with
    | inl j => simp [sum_children, contrast_ll, contrast_rl, ih, score]
    | inr j => simp [sum_children, contrast_lr, contrast_rr, Finset.sum_sub_distrib, ih, score]

private theorem contrast_mul_root (b : ℕ) (c : Ix b → ℤ) :
    (contrast b *ᵥ c) (root b) = 0 := by
  simp [mulVec_apply_eq_sum, contrast]

private theorem contrast_mul_inl (b : ℕ) (c : Ix (b + 1) → ℤ) (i : Ix b) :
    (contrast (b + 1) *ᵥ c) (.inl i) = (contrast b *ᵥ (fun j => c (.inl j))) i := by
  change (∑ j : Ix (b + 1), contrast (b + 1) (.inl i) j * c j) = _
  rw [sum_children]
  simp [contrast_ll, contrast_lr, mulVec_apply_eq_sum]

private theorem contrast_mul_inr (b : ℕ) (c : Ix (b + 1) → ℤ) (i : Ix b) :
    (contrast (b + 1) *ᵥ c) (.inr i) =
      if i = root b then (∑ j : Ix b, c (.inl j)) - ∑ j : Ix b, c (.inr j)
      else (contrast b *ᵥ (fun j => c (.inr j))) i := by
  change (∑ j : Ix (b + 1), contrast (b + 1) (.inr i) j * c j) = _
  rw [sum_children]
  simp only [contrast_rl, contrast_rr]
  by_cases h : i = root b <;> simp [h, mulVec_apply_eq_sum, contrast, sub_eq_add_neg]

/-- If the total is nonnegative and every split is short, integrality forces both
child totals to be nonnegative at every level, down to the individual leaves. -/
private theorem leaves_nonneg (b : ℕ) (c : Ix b → ℤ)
    (h : ∀ i, |(contrast b *ᵥ c) i| ≤ 1) (hs : 0 ≤ ∑ j, c j) : ∀ j, 0 ≤ c j := by
  induction b with
  | zero => intro j; cases j; simpa only [sum_leaf] using hs
  | succ b ih =>
    rw [sum_children] at hs
    have hdiff := h (.inr (root b))
    rw [contrast_mul_inr, if_pos rfl, abs_le] at hdiff
    intro j
    cases j with
    | inl j =>
      apply ih (fun k => c (.inl k)) _ _ j
      · intro i; simpa only [contrast_mul_inl] using h (.inl i)
      · omega
    | inr j =>
      apply ih (fun k => c (.inr k)) _ _ j
      · intro i
        by_cases hi : i = root b
        · subst i; simp [contrast_mul_root]
        · simpa only [contrast_mul_inr, if_neg hi] using h (.inr i)
      · omega

private noncomputable def carry (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ) (j : Ix b) : ℤ :=
  v (.inl j) - (if j ∈ active b d then 2 else 1) * v (.inr j)

private theorem carry_neg (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ) (j : Ix b) :
    carry b d (-v) j = -carry b d v j := by
  simp [carry]
  ring

private theorem block_top (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ) (j : Ix b) :
    (blockMat b d *ᵥ v) (.inl j) = (if j ∈ active b d then 1 else 2) * v (.inl j) := by
  unfold blockMat
  erw [fromBlocks_mulVec]
  simp only [Sum.elim_inl, zero_mulVec, add_zero, mulVec_diagonal, Function.comp_apply]

private theorem block_bottom (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ) (i : Ix b) :
    (blockMat b d *ᵥ v) (.inr i) =
      if i = root b then 2 * ∑ j : Ix b, v (.inr j) else -(contrast b *ᵥ carry b d v) i := by
  unfold blockMat
  erw [fromBlocks_mulVec]
  simp only [Sum.elim_inr, Pi.add_apply, mulVec, dotProduct, Function.comp_apply]
  by_cases hi : i = root b
  · simp only [if_pos hi, zero_mul, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  · simp only [if_neg hi, carry, contrast, mul_sub, Finset.sum_sub_distrib, neg_mul,
      Finset.sum_neg_distrib, mul_assoc]
    ring

private theorem sum_contrast_mul (b : ℕ) (c : Ix b → ℤ) :
    (∑ i, (contrast b *ᵥ c) i) = ∑ j, score b j * c j := by
  simp only [mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, contrast_col_sum]

/-- Orient the input by the sign of its total carry. In this orientation the root
row forces zero right inputs, and the score of each active leaf bounds its height. -/
private theorem oriented_height (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ)
    (hshort : ∀ i, |(blockMat b d *ᵥ v) i| ≤ 1) (hn : blockMat b d *ᵥ v ≠ 0)
    (ht : 0 ≤ ∑ j, carry b d v j) : (d : ℤ) ≤ ∑ i, (blockMat b d *ᵥ v) i := by
  have hr := hshort (.inr (root b))
  rw [block_bottom, if_pos rfl, abs_le] at hr
  have hsumw : (∑ j : Ix b, v (.inr j)) = 0 := by omega
  have hbot (i : Ix b) : (blockMat b d *ᵥ v) (.inr i) = -(contrast b *ᵥ carry b d v) i := by
    rw [block_bottom]
    by_cases hi : i = root b
    · subst i; simp [hsumw, contrast_mul_root]
    · rw [if_neg hi]
  have hc : ∀ j, 0 ≤ carry b d v j := leaves_nonneg b _ (fun i => by
    simpa only [hbot, abs_neg] using hshort (.inr i)) ht
  have hw_nonpos (j : Ix b) : v (.inr j) ≤ 0 := by
    have hj := hshort (.inl j)
    rw [block_top, abs_le] at hj
    have hcj := hc j
    by_cases ha : j ∈ active b d <;> simp [carry, ha] at hj hcj <;> omega
  have hw (j : Ix b) : v (.inr j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hw_nonpos i)).mp hsumw j (Finset.mem_univ j)
  have hcarry (j : Ix b) : carry b d v j = v (.inl j) := by simp [carry, hw]
  have hdummy (j : Ix b) (ha : j ∉ active b d) : carry b d v j = 0 := by
    have hj := hshort (.inl j)
    rw [block_top, if_neg ha, abs_le] at hj
    rw [hcarry]; omega
  have htop (j : Ix b) : (blockMat b d *ᵥ v) (.inl j) = carry b d v j := by
    rw [block_top, ← hcarry j]
    by_cases ha : j ∈ active b d
    · simp [ha]
    · simp [ha, hdummy j ha]
  have hheight : (∑ i, (blockMat b d *ᵥ v) i) = ∑ j, (1 - score b j) * carry b d v j := by
    rw [Fintype.sum_sum_type]
    simp only [htop, hbot, Finset.sum_neg_distrib, sum_contrast_mul, sub_mul, one_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_add_neg]
  have hcs : 1 ≤ ∑ j, carry b d v j := by
    by_contra! h
    have hzero : carry b d v = 0 := (Fintype.sum_eq_zero_iff_of_nonneg hc).mp (by omega)
    apply hn
    funext i
    cases i with
    | inl j => simp [htop, hzero]
    | inr j => simp [hbot, hzero]
  have hweight (j : Ix b) : ((d : ℤ) + 1) * carry b d v j ≤ (1 - score b j) * carry b d v j := by
    by_cases ha : j ∈ active b d
    · apply mul_le_mul_of_nonneg_right _ (hc j)
      have hs : score b j ≤ -(d : ℤ) := (Finset.mem_filter.mp ha).2
      omega
    · simp [hdummy j ha]
  rw [hheight]
  calc
    (d : ℤ) ≤ ((d : ℤ) + 1) * 1 := by omega
    _ ≤ ((d : ℤ) + 1) * ∑ j, carry b d v j := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ∑ j, ((d : ℤ) + 1) * carry b d v j := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun j _ => hweight j

theorem block_height (b d : ℕ) (v : (Ix b ⊕ Ix b) → ℤ)
    (hshort : ∀ i, |(blockMat b d *ᵥ v) i| ≤ 1) (hn : blockMat b d *ᵥ v ≠ 0) :
    (d : ℤ) ≤ |∑ i, (blockMat b d *ᵥ v) i| := by
  by_cases ht : 0 ≤ ∑ j, carry b d v j
  · exact (oriented_height b d v hshort hn ht).trans (le_abs_self _)
  · have hshort' (i) : |(blockMat b d *ᵥ (-v)) i| ≤ 1 := by
      simpa only [mulVec_neg, Pi.neg_apply, abs_neg] using hshort i
    have hn' : blockMat b d *ᵥ (-v) ≠ 0 := by simpa only [mulVec_neg, neg_ne_zero] using hn
    have ht' : 0 ≤ ∑ j, carry b d (-v) j := by
      simp only [carry_neg, Finset.sum_neg_distrib]; omega
    have h := (oriented_height b d (-v) hshort' hn' ht').trans (le_abs_self _)
    simpa only [mulVec_neg, Pi.neg_apply, Finset.sum_neg_distrib, abs_neg] using h

end HaarCube
