import Submission.Graph.AlgebraicLowerGraph

/-!
# Dyadic scale selection and the quantitative padding loss

The logarithm is taken to the natural-number base `2^b`. Thus the chosen field
exponent is maximal with `2 * (2^ℓ)^b ≤ n`, including odd values of `n`.
The real-power calculation retains the explicit constant from the lower route.
-/

noncomputable section

namespace Erdos571Proof.AlgebraicLower

/-- A dyadic field size at or above the prescribed threshold, whose graph fits
inside `n` vertices while the graph at the next field size does not. -/
theorem exists_dyadic_scale {b ℓ₀ n : ℕ} (hb : 0 < b)
    (hn : 2 * (2 ^ ℓ₀) ^ b ≤ n) :
    ∃ ℓ : ℕ, ℓ₀ ≤ ℓ ∧ 2 * (2 ^ ℓ) ^ b ≤ n ∧ n < 2 * (2 ^ (ℓ + 1)) ^ b := by
  have hb2 : 1 < 2 ^ b := Nat.one_lt_pow hb.ne' (by decide)
  have hn2 : 2 ≤ n := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hn
  have hn0 : n / 2 ≠ 0 := (Nat.div_pos hn2 (by decide)).ne'
  have hpow (j : ℕ) : (2 ^ j) ^ b = (2 ^ b) ^ j := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm j b]
  have hlow : (2 ^ b) ^ ℓ₀ ≤ n / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    simpa only [hpow, Nat.mul_comm] using hn
  let ℓ := Nat.log (2 ^ b) (n / 2)
  refine ⟨ℓ, Nat.le_log_of_pow_le hb2 hlow, ?_, ?_⟩
  · have h := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
      (Nat.pow_log_le_self (2 ^ b) hn0)
    simpa only [hpow, Nat.mul_comm] using h
  · have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp
      (Nat.lt_pow_succ_log_self hb2 (n / 2))
    simpa only [hpow, Nat.succ_eq_add_one, Nat.mul_comm] using h

/-- The exponent has no hidden truncated-natural-subtraction issue. -/
theorem exponent_mul {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (b : ℝ) * (2 - (a : ℝ) / (b : ℝ)) = ((2 * b - a : ℕ) : ℝ) := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [Nat.cast_sub (by omega : a ≤ 2 * b), Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem exponent_eq_div {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    2 - (a : ℝ) / (b : ℝ) = ((2 * b - a : ℕ) : ℝ) / (b : ℝ) := by
  apply (eq_div_iff (by exact_mod_cast hb.ne' : (b : ℝ) ≠ 0)).mpr
  simpa only [mul_comm] using exponent_mul hab hb

theorem exponent_nonneg {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    0 ≤ 2 - (a : ℝ) / (b : ℝ) := by
  rw [exponent_eq_div hab hb]
  positivity

/-- The exact loss from taking the preceding dyadic scale and padding. -/
theorem density_after_padding {a b q n m : ℕ} (hab : a ≤ b) (hb : 0 < b)
    (hn : n ≤ 2 * (2 * q) ^ b) (hm : q ^ (2 * b - a) ≤ 2 * m) :
    (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * (2 - (a : ℝ) / (b : ℝ))) *
        (n : ℝ) ^ (2 - (a : ℝ) / (b : ℝ)) ≤ (m : ℝ) := by
  let α : ℝ := 2 - (a : ℝ) / (b : ℝ)
  have hα : 0 ≤ α := exponent_nonneg hab hb
  have he : (b : ℝ) * α = ((2 * b - a : ℕ) : ℝ) := exponent_mul hab hb
  have hnR : (n : ℝ) ≤ (2 : ℝ) ^ (b + 1) * (q : ℝ) ^ b := by
    have h : (n : ℝ) ≤ 2 * (2 * (q : ℝ)) ^ b := by exact_mod_cast hn
    convert h using 1
    rw [mul_pow, pow_succ]
    ring
  have hqpow : ((q : ℝ) ^ b) ^ α = (q : ℝ) ^ (2 * b - a) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg q), he, Real.rpow_natCast]
  have hpower : (n : ℝ) ^ α ≤
      (2 : ℝ) ^ (((b : ℝ) + 1) * α) * (q : ℝ) ^ (2 * b - a) := by
    calc
      (n : ℝ) ^ α ≤ ((2 : ℝ) ^ (b + 1) * (q : ℝ) ^ b) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hnR hα
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), hqpow,
          ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [Nat.cast_add, Nat.cast_one]
  have hc : 0 ≤ (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * α) := by positivity
  have hcancel : (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * α) *
      (2 : ℝ) ^ (((b : ℝ) + 1) * α) = 1 / 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h : -1 - ((b : ℝ) + 1) * α + ((b : ℝ) + 1) * α = -1 := by ring
    rw [h, Real.rpow_neg_one]
    norm_num
  have hmR : (q : ℝ) ^ (2 * b - a) ≤ 2 * (m : ℝ) := by exact_mod_cast hm
  calc
    (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * α) * (n : ℝ) ^ α ≤
        (2 : ℝ) ^ (-1 - ((b : ℝ) + 1) * α) *
          ((2 : ℝ) ^ (((b : ℝ) + 1) * α) * (q : ℝ) ^ (2 * b - a)) :=
      mul_le_mul_of_nonneg_left hpower hc
    _ = (1 / 2) * (q : ℝ) ^ (2 * b - a) := by rw [← mul_assoc, hcancel]
    _ ≤ (m : ℝ) := by linarith

end Erdos571Proof.AlgebraicLower
