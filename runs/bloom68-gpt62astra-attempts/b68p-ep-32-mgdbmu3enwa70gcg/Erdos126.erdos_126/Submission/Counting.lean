import Submission.Base

/-! At each level, twice the total kernel is the sum of the squared differences
between the counts of each label and its flip. -/

namespace Erdos126

/-- The contribution of a vertex tagged `t` to the imbalance at label `l`. -/
private noncomputable def tagWeight {m : ℕ} (t l : ℕ × ZMod m) : ℝ := by
  classical exact (if l = t then 1 else 0) - (if l = flipTag t then 1 else 0)

private theorem tagWeight_flip {m : ℕ} (t l : ℕ × ZMod m) :
    tagWeight t (flipTag l) = -tagWeight t l := by
  have h : Function.Involutive (@flipTag m) := flipTag_flipTag
  simp only [tagWeight, h.eq_iff, flipTag_flipTag, neg_sub]

/-- Summing against one vertex's weights selects two values, with opposite signs. -/
private theorem sum_tagWeight_mul {m : ℕ} {L : Finset (ℕ × ZMod m)} {t : ℕ × ZMod m}
    (ht : t ∈ L) (hf : flipTag t ∈ L) (f : ℕ × ZMod m → ℝ) :
    ∑ l ∈ L, tagWeight t l * f l = f t - f (flipTag t) := by
  classical
  simp [tagWeight, sub_mul, ite_mul, Finset.sum_sub_distrib, ht, hf]

/-- The kernel at a single level has nonnegative total, including when some tags
are fixed by the flip. -/
private theorem kern1_total_nonneg (B : Finset ℕ) (p j : ℕ) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, kern1 p j a b := by
  classical
  let t := tag p j
  let L := B.image t ∪ B.image (fun a => flipTag (t a))
  let d := fun l => ∑ b ∈ B, tagWeight (t b) l
  have d_flip (l) : d (flipTag l) = -d l := by
    simp only [d, tagWeight_flip, Finset.sum_neg_distrib]
  change 0 ≤ ∑ a ∈ B, d (t a)
  have hsq : ∑ l ∈ L, d l ^ 2 = 2 * ∑ a ∈ B, d (t a) := calc
    ∑ l ∈ L, d l ^ 2 = ∑ l ∈ L, ∑ a ∈ B, tagWeight (t a) l * d l := by
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_mul, pow_two]
    _ = ∑ a ∈ B, ∑ l ∈ L, tagWeight (t a) l * d l := Finset.sum_comm
    _ = ∑ a ∈ B, (d (t a) - d (flipTag (t a))) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact sum_tagWeight_mul (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x => flipTag (t x)) ha)) d
    _ = 2 * ∑ a ∈ B, d (t a) := by
      simp only [d_flip, sub_neg_eq_add, Finset.sum_add_distrib, two_mul]
  have hnonneg : 0 ≤ ∑ l ∈ L, d l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg (d l)
  exact nonneg_of_mul_nonneg_right (hsq ▸ hnonneg) zero_lt_two

/-- The total kernel over ordered pairs of vertices is nonnegative at every height. -/
theorem kern_total_nonneg (B : Finset ℕ) (H p : ℕ) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, kern H p a b := by
  classical
  unfold kern
  calc
    0 ≤ ∑ i ∈ Finset.range (Nat.log p H), ∑ a ∈ B, ∑ b ∈ B, kern1 p (i + 1) a b :=
      Finset.sum_nonneg fun i _ => kern1_total_nonneg B p (i + 1)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

end Erdos126
