import Submission.BlockBase

/-! Convolution and block estimates for the normalized central binomial coefficients. -/
namespace Erdos66
open Finset Real

private theorem ref_step (n : ℕ) :
    ((n : ℝ) + 1) * refSeq (n + 1) = ((n : ℝ) + 1 / 2) * refSeq n := by
  have h : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * (n : ℝ) + 1) * n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold refSeq
  rw [← mul_div_assoc, h, pow_succ]
  ring

theorem ref_pos (n : ℕ) : 0 < refSeq n := by
  unfold refSeq
  exact div_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos n)) (by positivity)

theorem ref_anti : Antitone refSeq := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) + 1 by positivity)
  rw [ref_step]
  exact mul_le_mul_of_nonneg_right (by linarith) (ref_pos n).le

theorem ref_slow {x y : ℕ} (h : x ≤ y) : (x : ℝ) * refSeq x ≤ (y : ℝ) * refSeq y := by
  have hm : Monotone (fun n : ℕ ↦ (n : ℝ) * refSeq n) := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    simp only [Nat.cast_add_one, ref_step]
    exact mul_le_mul_of_nonneg_right (by linarith) (ref_pos n).le
  exact hm h

/-- Add the summand of weight `i + c` to its reflection of weight `n - i + c`. -/
private theorem ref_weight (n : ℕ) (c : ℝ) :
    ((n : ℝ) + 2 * c) * (∑ i ∈ range (n + 1), refSeq i * refSeq (n - i)) =
      2 * ∑ i ∈ range (n + 1), ((i : ℝ) + c) * refSeq i * refSeq (n - i) := by
  let F (i : ℕ) := ((i : ℝ) + c) * refSeq i * refSeq (n - i)
  calc
    _ = ∑ i ∈ range (n + 1), (F i + F (n - i)) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      dsimp [F]
      rw [Nat.sub_sub_self hin, Nat.cast_sub hin]
      ring
    _ = _ := by
      rw [sum_add_distrib, two_mul]
      exact congrArg ((∑ i ∈ range (n + 1), F i) + ·) (sum_range_reflect F (n + 1))

theorem ref_conv (n : ℕ) : ∑ i ∈ range (n + 1), refSeq i * refSeq (n - i) = 1 := by
  induction n with
  | zero => simp [refSeq]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    calc
      _ = 2 * ∑ i ∈ range (n + 1 + 1), (i : ℝ) * refSeq i * refSeq (n + 1 - i) := by
        simpa using ref_weight (n + 1) 0
      _ = 2 * ∑ i ∈ range (n + 1), ((i : ℝ) + 1 / 2) * refSeq i * refSeq (n - i) := by
        rw [sum_range_succ']
        simp [ref_step]
      _ = _ := by rw [← ref_weight, ih]; norm_num

theorem ref_sq (n : ℕ) : ((n : ℝ) + 1) * refSeq n ^ 2 ≤ 1 := by
  calc
    _ = ∑ _i ∈ range (n + 1), refSeq n * refSeq n := by simp [sq]
    _ ≤ ∑ i ∈ range (n + 1), refSeq i * refSeq (n - i) := by
      refine sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul (ref_anti (Nat.le_of_lt_succ (mem_range.mp hi)))
        (ref_anti (Nat.sub_le n i)) (ref_pos n).le (ref_pos i).le
    _ = 1 := ref_conv n

theorem refZ_le {x : ℤ} {t : ℝ} (hx : exp t ≤ (x : ℝ)) : refZ x ≤ exp (-t / 2) := by
  refine le_of_sq_le_sq ?_ (exp_pos _).le
  apply le_of_mul_le_mul_left _ (exp_pos t)
  rw [sq (exp _), ← exp_add, ← exp_add, show t + (-t / 2 + -t / 2) = 0 by ring, exp_zero]
  refine (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans (ref_sq x.toNat)
  have hx' : (x : ℝ) ≤ (x.toNat : ℝ) := by exact_mod_cast Int.self_le_toNat x
  exact hx.trans (hx'.trans (le_add_of_nonneg_right zero_le_one))

theorem refZ_pos (x : ℤ) : 0 < refZ x := ref_pos x.toNat

theorem ideal_nonneg (a b : ℕ) (n : ℤ) : 0 ≤ ideal a b n := by
  unfold ideal
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun x _ ↦
    mul_nonneg (refZ_pos x).le (refZ_pos _).le)

private theorem ref_block_card (a : ℕ) : (#(block a) : ℝ) ≤ 5 * exp a := by
  calc
    _ ≤ (⌈exp ((a : ℝ) + 1)⌉ : ℝ) := by
      rw [block, Int.card_Ico, ← Int.cast_natCast, Int.cast_le, Int.ofNat_toNat]
      exact max_le (sub_le_self _ (Int.ceil_nonneg (exp_pos _).le))
        (Int.ceil_nonneg (exp_pos _).le)
    _ ≤ exp ((a : ℝ) + 1) + 1 := (Int.ceil_lt_add_one _).le
    _ ≤ 5 * exp a := by
      rw [exp_add]
      linarith [mul_le_mul_of_nonneg_left exp_one_lt_three.le (exp_pos (a : ℝ)).le,
        one_le_exp (Nat.cast_nonneg a)]

theorem ideal_le (a b : ℕ) (n : ℤ) : ideal a b n ≤ 10 * exp (((a : ℝ) - b) / 2) := by
  have ho : (ords a b : ℝ) ≤ 2 := by unfold ords; split <;> norm_num
  have hc : (#(cells n (block a) (block b)) : ℝ) ≤ 5 * exp a := by
    exact (Nat.cast_le.mpr (card_filter_le _ _)).trans (ref_block_card a)
  calc
    _ ≤ (ords a b : ℝ) * ∑ _x ∈ cells n (block a) (block b),
        exp (-(a : ℝ) / 2) * exp (-(b : ℝ) / 2) := by
      unfold ideal
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx ↦ ?_) (Nat.cast_nonneg _)
      obtain ⟨ha, hb⟩ := mem_cells.mp hx
      exact mul_le_mul (refZ_le (mem_block.mp ha).1) (refZ_le (mem_block.mp hb).1)
        (refZ_pos _).le (exp_pos _).le
    _ ≤ 2 * (5 * exp a * (exp (-(a : ℝ) / 2) * exp (-(b : ℝ) / 2))) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul ho (mul_le_mul_of_nonneg_right hc (by positivity))
        (by positivity) (by norm_num)
    _ = _ := by
      rw [show ((a : ℝ) - b) / 2 = a + (-(a : ℝ) / 2 + -(b : ℝ) / 2) by ring,
        exp_add, exp_add]
      ring

theorem ideals_le (b : ℕ) (n : ℤ) : (∑ a ∈ range (b + 1), ideal a b n) ≤ 100 := by
  have hr : exp (-1 / 2) ≤ 2 / 3 := by
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (1 / 2)]
  have hsum : (∑ i ∈ range (b + 1), exp (-1 / 2) ^ i) ≤ 10 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - exp (-1 / 2) by linarith)
    rw [geom_sum_mul_neg]
    linarith [pow_nonneg (exp_pos (-1 / 2)).le (b + 1)]
  rw [← sum_range_reflect]
  calc
    _ ≤ ∑ i ∈ range (b + 1), 10 * exp (-1 / 2) ^ i := by
      refine sum_le_sum fun i hi ↦ (ideal_le (b - i) b n).trans_eq ?_
      rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hi)), ← exp_nat_mul]
      congr 2
      ring
    _ ≤ 100 := by rw [← Finset.mul_sum]; linarith

end Erdos66
