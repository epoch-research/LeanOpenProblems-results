import Submission.Common

open scoped BigOperators

namespace Erdos126Proof

noncomputable section

variable {ι κ : Type*} [AddCommGroup κ] [DecidableEq κ]

/-- Occupied residues whose negatives are also occupied. Self-opposite residues
are allowed here, but their features are zero. -/
def activeResidues (A : Finset ι) (ρ : ι → κ) : Finset κ :=
  (A.image ρ).filter fun r => -r ∈ A.image ρ

/-- The signed indicator of the two residue classes `r` and `-r`. -/
def residueFeature (ρ : ι → κ) (r : κ) (a : ι) : ℝ :=
  (if ρ a = r then 1 else 0) - (if ρ a = -r then 1 else 0)

/-- The level Gram kernel. The factor `1 / 2` compensates for the two
orientations of each non-self-opposite pair of occupied residue classes. -/
def levelGram (A : Finset ι) (ρ : ι → κ) (a b : ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ r ∈ activeResidues A ρ, residueFeature ρ r a * residueFeature ρ r b

@[simp] theorem mem_activeResidues (A : Finset ι) (ρ : ι → κ) (r : κ) :
    r ∈ activeResidues A ρ ↔ r ∈ A.image ρ ∧ -r ∈ A.image ρ := by
  simp [activeResidues]

@[simp] theorem neg_mem_activeResidues (A : Finset ι) (ρ : ι → κ) (r : κ) :
    -r ∈ activeResidues A ρ ↔ r ∈ activeResidues A ρ := by
  simp only [mem_activeResidues, neg_neg, and_comm]

@[simp] theorem residueFeature_neg (ρ : ι → κ) (r : κ) (a : ι) :
    residueFeature ρ (-r) a = -residueFeature ρ r a := by
  simp only [residueFeature, neg_neg]
  ring

/-- A self-opposite residue contributes the zero feature. -/
theorem residueFeature_eq_zero_of_self_opposite (ρ : ι → κ) {r : κ}
    (hr : r = -r) (a : ι) : residueFeature ρ r a = 0 := by
  simp only [residueFeature, ← hr, sub_self]

/-- Summing against one feature only sees the two opposite residues. -/
theorem sum_residueFeature_mul (A : Finset ι) (ρ : ι → κ) (a : ι) (f : κ → ℝ) :
    (∑ r ∈ activeResidues A ρ, residueFeature ρ r a * f r) =
      if ρ a ∈ activeResidues A ρ then f (ρ a) - f (-ρ a) else 0 := by
  simp only [residueFeature, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← neg_eq_iff_eq_neg, Finset.sum_ite_eq,
    neg_mem_activeResidues]
  split_ifs <;> simp

/-- A global entry formula, without membership hypotheses on `a` or `b`. -/
theorem levelGram_eq_feature (A : Finset ι) (ρ : ι → κ) (a b : ι) :
    levelGram A ρ a b =
      if ρ a ∈ activeResidues A ρ then residueFeature ρ (ρ a) b else 0 := by
  rw [levelGram, sum_residueFeature_mul]
  simp only [residueFeature_neg]
  split_ifs <;> ring

/-- The kernel is symmetric even away from the set used to define its features. -/
theorem levelGram_comm (A : Finset ι) (ρ : ι → κ) (a b : ι) :
    levelGram A ρ a b = levelGram A ρ b a := by
  unfold levelGram
  congr 1
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

/-- The quadratic form is a sum of squares on any finite test set `B`,
not just on the set `A` used to select the features. -/
theorem levelGram_sum_squares (A B : Finset ι) (ρ : ι → κ) (v : ι → ℝ) :
    (∑ a ∈ B, ∑ b ∈ B, v a * v b * levelGram A ρ a b) =
      (1 / 2 : ℝ) * ∑ r ∈ activeResidues A ρ,
        (∑ a ∈ B, v a * residueFeature ρ r a) ^ 2 := by
  calc
    _ = (1 / 2 : ℝ) * ∑ a ∈ B, ∑ b ∈ B, ∑ r ∈ activeResidues A ρ,
          (v a * residueFeature ρ r a) * (v b * residueFeature ρ r b) := by
      simp only [levelGram, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro r hr
      ring
    _ = (1 / 2 : ℝ) * ∑ r ∈ activeResidues A ρ, ∑ a ∈ B, ∑ b ∈ B,
          (v a * residueFeature ρ r a) * (v b * residueFeature ρ r b) := by
      congr 1
      calc
        _ = ∑ a ∈ B, ∑ r ∈ activeResidues A ρ, ∑ b ∈ B,
              (v a * residueFeature ρ r a) * (v b * residueFeature ρ r b) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ = (1 / 2 : ℝ) * ∑ r ∈ activeResidues A ρ,
          (∑ a ∈ B, v a * residueFeature ρ r a) ^ 2 := by
      congr 1
      apply Finset.sum_congr rfl
      intro r hr
      rw [pow_two, Finset.sum_mul_sum]

/-- In particular, the level kernel is positive semidefinite on every finite set. -/
theorem levelGram_psdOn (A B : Finset ι) (ρ : ι → κ) : PSDOn B (levelGram A ρ) := by
  intro v
  rw [levelGram_sum_squares]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => sq_nonneg _)

/-- A self-opposite residue gives an identically zero row. -/
theorem levelGram_eq_zero_of_self_opposite (A : Finset ι) (ρ : ι → κ) {a : ι}
    (ha : ρ a = -ρ a) (b : ι) : levelGram A ρ a b = 0 := by
  rw [levelGram_eq_feature]
  simp [residueFeature_eq_zero_of_self_opposite ρ ha]

/-- An unoccupied opposite residue gives an identically zero row. -/
theorem levelGram_eq_zero_of_opposite_not_mem (A : Finset ι) (ρ : ι → κ) {a : ι}
    (ha : -ρ a ∉ A.image ρ) (b : ι) : levelGram A ρ a b = 0 := by
  rw [levelGram_eq_feature]
  simp [ha]

/-- The explicit level kernel on the defining set. Opposite non-self classes
have entry `-1`, equal active non-self classes have entry `1`, and all other
entries are zero. -/
theorem levelGram_eq (A : Finset ι) (ρ : ι → κ) {a b : ι}
    (ha : a ∈ A) (hb : b ∈ A) :
    levelGram A ρ a b =
      if ρ a = -ρ a then 0
      else if ρ a = -ρ b then -1
      else if ρ a = ρ b ∧ -ρ a ∈ A.image ρ then 1 else 0 := by
  by_cases hs : ρ a = -ρ a
  · rw [if_pos hs, levelGram_eq_zero_of_self_opposite A ρ hs b]
  have haim : ρ a ∈ A.image ρ := Finset.mem_image_of_mem ρ ha
  rw [if_neg hs, levelGram_eq_feature]
  by_cases ho : ρ a = -ρ b
  · have hbo : ρ b = -ρ a := (neg_eq_iff_eq_neg.mpr ho).symm
    have him : -ρ a ∈ A.image ρ := Finset.mem_image.mpr ⟨b, hb, hbo⟩
    have hba : ρ b ≠ ρ a := by
      intro h
      exact hs (ho.trans (congrArg Neg.neg h))
    rw [if_pos ho, if_pos ((mem_activeResidues A ρ (ρ a)).mpr ⟨haim, him⟩)]
    norm_num only [residueFeature, if_neg hba, if_pos hbo, zero_sub]
  · have hbo : ρ b ≠ -ρ a := fun h => ho (neg_eq_iff_eq_neg.mp h.symm)
    rw [if_neg ho]
    simp only [mem_activeResidues, haim, true_and, residueFeature, if_neg hbo, sub_zero]
    by_cases he : ρ a = ρ b
    · rw [if_pos he.symm]
      by_cases hm : -ρ a ∈ A.image ρ
      · rw [if_pos hm, if_pos ⟨he, hm⟩]
      · rw [if_neg hm, if_neg (fun h => hm h.2)]
    · simp only [he, Ne.symm he, if_false, false_and, ite_self]

/-- The uniform difference-of-indicators formula for the level kernel. -/
theorem levelGram_eq_indicators (A : Finset ι) (ρ : ι → κ) {a b : ι}
    (ha : a ∈ A) (hb : b ∈ A) :
    levelGram A ρ a b =
      (if ρ a = ρ b ∧ ρ a ≠ -ρ a ∧ -ρ a ∈ A.image ρ then (1 : ℝ) else 0) -
      (if ρ a = -ρ b ∧ ρ a ≠ -ρ a then 1 else 0) := by
  rw [levelGram_eq A ρ ha hb]
  by_cases hs : ρ a = -ρ a
  · rw [if_pos hs, if_neg (fun h => h.2.1 hs), if_neg (fun h => h.2 hs)]
    norm_num
  simp only [ne_eq, hs, if_false, not_false_eq_true, true_and, and_true]
  by_cases ho : ρ a = -ρ b
  · have he : ρ a ≠ ρ b := by
      intro h
      exact hs (ho.trans (congrArg Neg.neg h.symm))
    simp only [if_pos ho, he, false_and, if_false]
    norm_num
  · simp only [if_neg ho, sub_zero]

/-- The diagonal detects precisely the active, non-self-opposite classes. -/
theorem levelGram_diag (A : Finset ι) (ρ : ι → κ) {a : ι} (ha : a ∈ A) :
    levelGram A ρ a a =
      if ρ a ≠ -ρ a ∧ -ρ a ∈ A.image ρ then 1 else 0 := by
  rw [levelGram_eq A ρ ha ha]
  by_cases hs : ρ a = -ρ a
  · rw [if_pos hs, if_neg (fun h => h.1 hs)]
  · simp only [ne_eq, hs, if_false, not_false_eq_true, eq_self, true_and]

/-- Every diagonal entry is nonnegative. -/
theorem levelGram_diag_nonneg (A : Finset ι) (ρ : ι → κ) {a : ι} (ha : a ∈ A) :
    0 ≤ levelGram A ρ a a := by
  rw [levelGram_diag A ρ ha]
  split_ifs <;> norm_num

/-- The diagonal contribution of a single level is at most one. -/
theorem levelGram_diag_le_one (A : Finset ι) (ρ : ι → κ) {a : ι} (ha : a ∈ A) :
    levelGram A ρ a a ≤ 1 := by
  rw [levelGram_diag A ρ ha]
  split_ifs <;> norm_num

/-- The negative part records just the occupied opposite, non-self classes.
The occupancy is automatic because both arguments lie in `A`. -/
theorem levelGram_negativePart (A : Finset ι) (ρ : ι → κ) {a b : ι}
    (ha : a ∈ A) (hb : b ∈ A) :
    max (-(levelGram A ρ a b)) 0 =
      if ρ a = -ρ b ∧ ρ a ≠ -ρ a then 1 else 0 := by
  rw [levelGram_eq A ρ ha hb]
  by_cases hs : ρ a = -ρ a
  · rw [if_pos hs, if_neg (fun h => h.2 hs)]
    norm_num
  simp only [ne_eq, hs, if_false, not_false_eq_true, and_true]
  by_cases ho : ρ a = -ρ b
  · simp only [if_pos ho]
    norm_num
  · simp only [if_neg ho]
    split_ifs <;> norm_num

/-- Two points in the same active non-self class have equal signs: choose a
point in the occupied opposite class, to which both signs must be opposite. -/
theorem levelGram_same_class_sign (A : Finset ι) (ρ : ι → κ) (σ : ι → ℝ)
    (hσ : ∀ a ∈ A, σ a = 1 ∨ σ a = -1)
    (hopposite : ∀ u ∈ A, ∀ v ∈ A,
      ρ u = -ρ v → ρ u ≠ -ρ u → σ u * σ v = -1)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A)
    (hnonself : ρ a ≠ -ρ a) (heq : ρ a = ρ b) (hoccupied : -ρ a ∈ A.image ρ) :
    σ a * σ b = 1 := by
  obtain ⟨z, hz, hzρ⟩ := Finset.mem_image.mp hoccupied
  have haz : ρ a = -ρ z := by rw [hzρ, neg_neg]
  have hbz : ρ b = -ρ z := heq.symm.trans haz
  have hbnonself : ρ b ≠ -ρ b := by simpa only [← heq] using hnonself
  have hazsign : σ a * σ z = -1 := hopposite a ha z hz haz hnonself
  have hbzsign : σ b * σ z = -1 := hopposite b hb z hz hbz hbnonself
  have hzz : σ z * σ z = 1 := by
    rcases hσ z hz with h | h <;> rw [h] <;> norm_num
  calc
    σ a * σ b = (σ a * σ b) * (σ z * σ z) := by rw [hzz, mul_one]
    _ = (σ a * σ z) * (σ b * σ z) := by ring
    _ = 1 := by rw [hazsign, hbzsign]; norm_num

/-- Any sign function reversing all opposite non-self pairs switches the level
kernel to its entrywise absolute value. The same `σ` may be used at many levels. -/
theorem levelGram_switching (A : Finset ι) (ρ : ι → κ) (σ : ι → ℝ)
    (hσ : ∀ a ∈ A, σ a = 1 ∨ σ a = -1)
    (hopposite : ∀ u ∈ A, ∀ v ∈ A,
      ρ u = -ρ v → ρ u ≠ -ρ u → σ u * σ v = -1)
    {a b : ι} (ha : a ∈ A) (hb : b ∈ A) :
    σ a * σ b * levelGram A ρ a b = |levelGram A ρ a b| := by
  simp only [levelGram_eq A ρ ha hb]
  split_ifs with hs ho he
  · simp
  · rw [hopposite a ha b hb ho hs]
    norm_num
  · rw [levelGram_same_class_sign A ρ σ hσ hopposite ha hb hs he.1 he.2]
    norm_num
  · simp

end

end Erdos126Proof
