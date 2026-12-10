import FormalConjecturesUtil

/-!
# Logarithmic growth from a cubic bound
-/

namespace Erdos126Aux

open Filter

/-- A cubic upper bound on `n` in terms of `f n + 1` forces `f n` to dominate `log n`. -/
theorem tendsto_div_log_of_cubic (f : ℕ → ℕ) (h : ∀ n, n ≤ 16 * (f n + 1) ^ 3) :
    Filter.Tendsto (fun n : ℕ => f n / Real.log n) Filter.atTop Filter.atTop := by
  have hroot (n : ℕ) : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 3 * ((f n : ℝ) + 1) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)).2
    rw [Real.rpow_ofNat, mul_pow]
    calc
      (n : ℝ) ≤ 16 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast h n
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hlog := (isLittleO_log_rpow_atTop (r := (3 : ℝ)⁻¹) (by norm_num)).natCast_atTop
  refine tendsto_atTop.2 fun b => ?_
  -- An extra copy of `log n`, eventually at least one, absorbs the `+ 1` in `hroot`.
  filter_upwards [(hlog.const_mul_left (3 * (b + 1))).bound zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn h₁
  change 1 ≤ Real.log n at h₁
  simp only [one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn
  apply (le_div_iff₀ (zero_lt_one.trans_le h₁)).2
  linarith only [h₁, (le_abs_self _).trans (hn.trans (hroot n))]

end Erdos126Aux
