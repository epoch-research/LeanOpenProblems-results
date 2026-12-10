import FormalConjecturesUtil

/-!
# Growth from a cubic bound

For `n > 257`, the polynomial hypothesis gives `n ≤ 275 * (f n)^3`. Comparing this
with `(Real.log n)^3 = o(n)` shows that `f n / Real.log n` tends to infinity.
-/

open Filter

namespace E126

theorem limit_of_poly (f : ℕ → ℕ) (hf : ∀ n, n ≤ 257 + 2 * f n * (1 + 8 * (f n)^2)) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop atTop := by
  have hpoly (n : ℕ) (hn : 257 < n) : (n : ℝ) ≤ 275 * (f n : ℝ) ^ 3 := by
    have hf1 : 1 ≤ f n := Nat.one_le_iff_ne_zero.mpr fun hz =>
      hn.not_ge (by simpa [hz] using hf n)
    have hf3 : f n ≤ (f n) ^ 3 := le_self_pow₀ hf1 (by decide)
    exact_mod_cast (show n ≤ 275 * (f n) ^ 3 by nlinarith only [hf n, hf1, hf3])
  refine tendsto_atTop.2 fun b => ?_
  -- Every constant multiple of (log n)³ is eventually bounded by n.
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
      (275 * b ^ 3)).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.def zero_lt_one, eventually_gt_atTop (257 : ℕ)] with n hlog hn
  have hlog' : 275 * b ^ 3 * Real.log n ^ 3 ≤ (n : ℝ) := by
    apply (Real.le_norm_self _).trans
    simpa only [Function.comp_apply, id_eq, one_mul, Real.norm_natCast] using hlog
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply (le_div_iff₀ (Real.log_pos hn1)).2
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (Nat.cast_nonneg _)
  rw [mul_pow]
  linarith only [hlog', hpoly n hn]

end E126
