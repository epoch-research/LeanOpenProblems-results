import FormalConjecturesUtil

/-!
# Optimizing the grid energy bound

For `r = n ^ (1 / 261)` and `n ≥ 1`, rounding `r` down gives a positive grid size
`b` with `r / 2 ≤ b` and `b ^ 261 ≤ n`.
-/

namespace Erdos104.GridOptimize

/-- Choosing the grid size `⌊n ^ (1 / 261)⌋₊` balances the two energy terms. -/
theorem energy_power {n M K : ℕ} (hn : 1 ≤ n)
    (h : ∀ b : ℕ, 0 < b → b * M ^ 2 ≤ K * n ^ 4 + K * b ^ 261 * n ^ 3) :
    (M : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) * (n : ℝ) ^ (2 - (1 : ℝ) / 522) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  let r := (n : ℝ) ^ ((1 : ℝ) / 261)
  let b := ⌊r⌋₊
  have hr : 1 ≤ r := Real.one_le_rpow hn₁ (by norm_num)
  have hb : 0 < b := (Nat.one_le_floor_iff r).2 hr
  have hhalf : r / 2 ≤ (b : ℝ) := (Nat.div_two_lt_floor hr).le
  have hbpow : (b : ℝ) ^ 261 ≤ (n : ℝ) := calc
    (b : ℝ) ^ 261 ≤ r ^ 261 :=
      pow_le_pow_left₀ (Nat.cast_nonneg b) (Nat.floor_le (zero_le_one.trans hr)) _
    _ = (n : ℝ) := by
      dsimp [r]
      rw [← Real.rpow_mul_natCast hn₀.le]
      norm_num
  have hbpowNat : b ^ 261 ≤ n := by exact_mod_cast hbpow
  have hnat : b * M ^ 2 ≤ 2 * K * n ^ 4 := calc
    b * M ^ 2 ≤ K * n ^ 4 + K * b ^ 261 * n ^ 3 := h b hb
    _ ≤ K * n ^ 4 + K * n * n ^ 3 := by gcongr
    _ = 2 * K * n ^ 4 := by ring
  have he : (b : ℝ) * (M : ℝ) ^ 2 ≤ 2 * (K : ℝ) * (n : ℝ) ^ 4 := by
    exact_mod_cast hnat
  have hsq : (M : ℝ) ^ 2 ≤ 4 * (K : ℝ) * (n : ℝ) ^ 4 / r := by
    apply (le_div_iff₀ (zero_lt_one.trans_le hr)).2
    linarith only [mul_le_mul_of_nonneg_right hhalf (sq_nonneg (M : ℝ)), he]
  have hscale : (n : ℝ) ^ 4 / r = ((n : ℝ) ^ (2 - (1 : ℝ) / 522)) ^ 2 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hn₀.le,
      show (2 - 1 / 522 : ℝ) * ↑(2 : ℕ) = 4 - 1 / 261 by norm_num,
      Real.rpow_sub hn₀, Real.rpow_ofNat]
  have hK : 4 * (K : ℝ) ≤ ((2 * K + 2 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith only [sq_nonneg (K : ℝ), Nat.cast_nonneg (α := ℝ) K]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (M : ℝ) ^ 2 ≤ 4 * (K : ℝ) * (n : ℝ) ^ 4 / r := hsq
    _ = (4 * (K : ℝ)) * ((n : ℝ) ^ (2 - (1 : ℝ) / 522)) ^ 2 := by
      rw [mul_div_assoc, hscale]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hK (sq_nonneg _)

end Erdos104.GridOptimize
