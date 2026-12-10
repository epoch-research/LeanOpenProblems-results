import Submission.PC.Primes
import Submission.PC.DictNum

/-! # Key and repair budgets

After comparing powers of two, one spare degree of `n` absorbs any fixed
coefficient and positive divisor, even with natural-number division.
-/

namespace PC

open Filter

private theorem degree_gap (d D c : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, D * n ^ d < n ^ (d + 1) / c := by
  filter_upwards [eventually_gt_atTop ((D + 1) * c)] with n hn
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hc, pow_succ']
  calc
    _ ≤ (D * n ^ d + n ^ d) * c :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.one_le_pow d n (by omega)) _)
    _ = ((D + 1) * c) * n ^ d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hn.le

/-- The private prime choices strictly outnumber the key count. -/
theorem key_budget : ∀ᶠ n : ℕ in atTop,
    2 ^ (n ^ 11) * (n ^ 16 * n ^ 7) ^ (n ^ 9) < (privatePool n).card ^ (n ^ 9) := by
  filter_upwards [privatePool_large, degree_gap 2 24 2 (by decide),
    eventually_gt_atTop (0 : ℕ)] with n hp hg hn
  rw [show n ^ 11 = n ^ 2 * n ^ 9 from pow_add n 2 9, pow_mul, ← mul_pow, ← pow_add n 16 7]
  apply Nat.pow_lt_pow_left _ (pow_ne_zero _ hn.ne')
  calc
    _ ≤ 2 ^ (n ^ 2) * (2 ^ n) ^ 23 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 23)
    _ = 2 ^ (n ^ 2 + n * 23) := by rw [pow_add, pow_mul]
    _ < 2 ^ (n ^ 3 / 2) := Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt (by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) n
      omega) hg)
    _ ≤ _ := hp

/-- The binary `u` budget still has room after doubling. -/
theorem u_budget : ∀ᶠ n : ℕ in atTop,
    2 * 2 ^ (n ^ 11) < (2 : ℕ) ^ (n ^ 16 / (128 * n ^ 4)) := by
  filter_upwards [degree_gap 11 2 128 (by decide), eventually_gt_atTop (0 : ℕ)] with n hg hn
  rw [← pow_succ' 2 (n ^ 11), show n ^ 16 = n ^ 12 * n ^ 4 from pow_add n 12 4,
    Nat.mul_div_mul_right _ _ (Nat.pow_pos hn)]
  apply Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt ?_ hg)
  have := Nat.pow_pos (n := 11) hn
  omega

/-- For fixed parameters the repair count fits below `2 ^ (n ^ 16 / c)`. -/
theorem repair_budget (A c C : ℕ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop,
    (C + 1) * 2 ^ (n ^ 11) * (n ^ 10 * (2 ^ (A * n ^ 6)) ^ 2 + 1) ^ (3 * n ^ 9) <
      2 ^ (n ^ 16 / c) := by
  let D := 2 + (2 * A + 3) * 3
  filter_upwards [dict_K_succ_le_strong A, degree_gap 15 D c hc,
    eventually_ge_atTop (C + 1)] with n hK hg hn
  have hC : C + 1 ≤ 2 ^ (n ^ 15) := (hn.trans (Nat.le_self_pow (by decide) n)).trans
    Nat.lt_two_pow_self.le
  have h11 : n ^ 11 ≤ n ^ 15 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 2 ^ (n ^ 15) * 2 ^ (n ^ 15) * (2 ^ ((2 * A + 3) * n ^ 6)) ^ (3 * n ^ 9) :=
      Nat.mul_le_mul (Nat.mul_le_mul hC (Nat.pow_le_pow_right (by decide) h11))
        (Nat.pow_le_pow_left hK _)
    _ = 2 ^ (D * n ^ 15) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; dsimp only [D]; ring
    _ < _ := Nat.pow_lt_pow_right (by decide) hg

end PC
