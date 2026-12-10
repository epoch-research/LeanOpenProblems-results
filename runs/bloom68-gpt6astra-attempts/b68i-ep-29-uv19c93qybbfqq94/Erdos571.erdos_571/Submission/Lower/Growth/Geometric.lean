import Mathlib

/-!
# Exact-power lower bounds from geometric orders

The orders `2*(2^k)^b` have bounded consecutive ratio. A greatest admissible
index and an exact real-power identity upgrade lower bounds on these orders
to all large orders, with a constant loss only and no epsilon in the exponent.
-/

noncomputable section

namespace Submission.Lower.Growth

/-- The finite-field vertex order. -/
def order (b k : ℕ) : ℕ := 2 * (2 ^ k) ^ b

/-- A fixed positive constant, independent of the graph order and power index. -/
def lowerConstant (b d : ℕ) : ℝ :=
  (2 * (2 * (2 : ℝ) ^ b) ^ ((d : ℝ) / b))⁻¹

theorem lowerConstant_pos (b d : ℕ) : 0 < lowerConstant b d := by
  unfold lowerConstant
  positivity

/-- The geometric order exceeds its index, which bounds the finite search. -/
theorem index_lt_order {b : ℕ} (hb : 0 < b) (k : ℕ) : k < order b k := by
  have hq : 0 < (2 : ℕ) ^ k := by positivity
  have hpow : (2 : ℕ) ^ k ≤ (2 ^ k) ^ b := by
    simpa only [pow_one] using Nat.pow_le_pow_right hq (show 1 ≤ b by omega)
  have hidx : k < (2 : ℕ) ^ k := Nat.lt_two_pow_self
  unfold order
  omega

/-- Choose the largest geometric construction that fits, including a prescribed
lower threshold on its index. -/
theorem exists_order_interval {b k₀ n : ℕ} (hb : 0 < b) (hn : order b k₀ ≤ n) :
    ∃ k : ℕ, k₀ ≤ k ∧ order b k ≤ n ∧ n < order b (k + 1) := by
  let k := Nat.findGreatest (fun j => order b j ≤ n) n
  have hk₀n : k₀ ≤ n := (index_lt_order hb k₀).le.trans hn
  have hk₀ : k₀ ≤ k := Nat.le_findGreatest hk₀n hn
  have hfit : order b k ≤ n := Nat.findGreatest_spec (P := fun j => order b j ≤ n) hk₀n hn
  refine ⟨k, hk₀, hfit, ?_⟩
  by_cases hsucc : k + 1 ≤ n
  · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => order b j ≤ n) (Nat.lt_succ_self k) hsucc)
  · exact (Nat.lt_of_not_ge hsucc).trans (index_lt_order hb (k + 1))

/-- Exact all-orders transfer. The input already permits padding to `n`; its
output uses the exact exponent `d/b` and a single explicit positive constant. -/
theorem lower_bound_from_geometric {b d k₀ : ℕ} (hb : 0 < b) (f : ℕ → ℝ)
    (h : ∀ k : ℕ, k₀ ≤ k → ∀ n : ℕ, order b k ≤ n →
      ((2 ^ k : ℕ) : ℝ) ^ d / 2 ≤ f n) :
    ∀ n : ℕ, order b k₀ ≤ n →
      lowerConstant b d * (n : ℝ) ^ ((d : ℝ) / b) ≤ f n := by
  intro n hn
  obtain ⟨k, hk, hfit, hupper⟩ := exists_order_interval hb hn
  let C : ℝ := 2 * (2 : ℝ) ^ b
  let α : ℝ := (d : ℝ) / b
  let q : ℝ := (2 ^ k : ℕ)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hC : 0 < C := by dsimp [C]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hnext : order b (k + 1) = (2 * 2 ^ b) * (2 ^ k) ^ b := by
    simp only [order, pow_succ, mul_pow]
    ring
  rw [hnext] at hupper
  have hnq : (n : ℝ) ≤ C * q ^ b := by
    dsimp [C, q]
    exact_mod_cast hupper.le
  have hexp : (b : ℝ) * α = d := by
    dsimp [α]
    field_simp
  have hpower : (q ^ b) ^ α = q ^ d := by
    rw [← Real.rpow_natCast_mul hq.le, hexp, Real.rpow_natCast]
  have hnpower : (n : ℝ) ^ α ≤ C ^ α * q ^ d := by
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg n) hnq hα
    rwa [Real.mul_rpow hC.le (pow_nonneg hq.le _), hpower] at hp
  have hCpow : C ^ α ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hC α)
  calc
    lowerConstant b d * (n : ℝ) ^ ((d : ℝ) / b) ≤
        lowerConstant b d * (C ^ α * q ^ d) :=
      mul_le_mul_of_nonneg_left hnpower (lowerConstant_pos b d).le
    _ = q ^ d / 2 := by
      change (2 * C ^ α)⁻¹ * (C ^ α * q ^ d) = q ^ d / 2
      field_simp
    _ ≤ f n := h k hk n hfit

end Submission.Lower.Growth
