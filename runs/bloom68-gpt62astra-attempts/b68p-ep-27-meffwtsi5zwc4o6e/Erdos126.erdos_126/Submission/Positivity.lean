import Submission.Kernel

/-! Positivity, symmetry and a diagonal bound for the truncated common-residue kernel. -/

namespace Erdos126

private theorem mirror_involutive {m : ℕ} : Function.Involutive (@mirror m) := by
  intro z
  simp [mirror]

/-- A weighted double sum distributes over a finite sum of kernels. -/
private theorem weighted_sum {α : Type*} (T : Finset ℕ) (w : ℕ → ℝ) (S : Finset α)
    (K : α → ℕ → ℕ → ℝ) :
    (∑ x ∈ T, ∑ y ∈ T, w x * w y * ∑ a ∈ S, K a x y) =
      ∑ a ∈ S, ∑ x ∈ T, ∑ y ∈ T, w x * w y * K a x y := by
  simp_rw [Finset.mul_sum]
  calc
    _ = ∑ x ∈ T, ∑ a ∈ S, ∑ y ∈ T, w x * w y * K a x y :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem level_nonneg (p k : ℕ) (T : Finset ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ x ∈ T, ∑ y ∈ T, w x * w y * level p k x y := by
  classical
  let S := T.image (label p k) ∪ T.image (fun y => mirror (label p k y))
  let v (x : ℕ) (a : ℕ × ZMod (p ^ k)) : ℝ :=
    (if label p k x = a then 1 else 0) - (if mirror (label p k x) = a then 1 else 0)
  -- The dot product of two signed label vectors is twice the level kernel.
  have gram (x y : ℕ) (hy : y ∈ T) :
      ∑ a ∈ S, v x a * v y a = 2 * level p k x y := by
    have ha : label p k y ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hy)
    have hm : mirror (label p k y) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem (fun i => mirror (label p k i)) hy)
    calc
      _ = v x (label p k y) - v x (mirror (label p k y)) := by
        simp [v, mul_sub, mul_ite, Finset.sum_sub_distrib, ha, hm]
      _ = _ := by
        simp only [v, level, mirror_involutive.eq_iff, mirror_involutive (label p k y)]
        ring
  suffices h : 0 ≤ (∑ x ∈ T, ∑ y ∈ T, w x * w y * level p k x y) * 2 by linarith
  calc
    0 ≤ ∑ a ∈ S, (∑ x ∈ T, w x * v x a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ a ∈ S, ∑ x ∈ T, ∑ y ∈ T, w x * w y * (v x a * v y a) := by
      simp only [sq, Finset.sum_mul_sum, mul_mul_mul_comm (w _) (v _ _)]
    _ = ∑ x ∈ T, ∑ y ∈ T, w x * w y * ∑ a ∈ S, v x a * v y a :=
      (weighted_sum T w S (fun a x y => v x a * v y a)).symm
    _ = _ := by
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y hy
      rw [gram x y hy]
      ring

/-- The quadratic form of the block kernel is nonnegative for all real weights. -/
theorem block_nonneg (H p : ℕ) (hp : p.Prime) (T : Finset ℕ) (w : ℕ → ℝ) :
    0 ≤ ∑ x ∈ T, ∑ y ∈ T, w x * w y * block H p x y := by
  simp only [block, ← mul_assoc, ← Finset.sum_mul]
  rw [weighted_sum T w _ (fun i x y => level p (i + 1) x y)]
  exact mul_nonneg (Finset.sum_nonneg fun i _ => level_nonneg p (i + 1) T w)
    (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))

theorem block_comm (H p x y : ℕ) : block H p x y = block H p y x := by
  have flip (k : ℕ) : label p k x = mirror (label p k y) ↔ label p k y = mirror (label p k x) :=
    eq_comm.trans mirror_involutive.eq_iff
  simp only [block, level, flip, eq_comm (a := label p _ x) (b := label p _ y)]

theorem block_diag_le {H p : ℕ} (hH : 0 < H) (hp : p.Prime) (x : ℕ) :
    block H p x x ≤ Real.log (2 * (H : ℝ)) := by
  have hlev (i : ℕ) : level p (i + 1) x x ≤ 1 := by
    unfold level
    split_ifs <;> norm_num
  have hsum : ∑ i ∈ Finset.range (Nat.log p (2 * H)), level p (i + 1) x x ≤
      (Nat.log p (2 * H) : ℝ) := by
    simpa using (Finset.sum_le_sum (s := Finset.range (Nat.log p (2 * H))) (fun i _ => hlev i))
  calc
    block H p x x ≤ (Nat.log p (2 * H) : ℝ) * Real.log p :=
      mul_le_mul_of_nonneg_right hsum (Real.log_nonneg (by exact_mod_cast hp.one_lt.le))
    _ = Real.log ((p : ℝ) ^ Nat.log p (2 * H)) := (Real.log_pow _ _).symm
    _ ≤ _ := by
      apply Real.log_le_log (pow_pos (by exact_mod_cast hp.pos) _)
      exact_mod_cast Nat.pow_log_le_self p (x := 2 * H) (by positivity)

end Erdos126
