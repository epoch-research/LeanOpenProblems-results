import FormalConjecturesUtil

/-!
# A cubic bound for the Erdős 126 limit

For `n ≥ 3`, the hypothesis gives `n ≤ 19 * (f n)^3`, whereas `(Real.log n)^3` is `o(n)`.
-/

open Filter

namespace Erdos126

theorem tendsto_of_cubic_bound {f : ℕ → ℕ}
    (h : ∀ n, 3 ≤ n → n ≤ 1 + 2 * f n * (1 + 8 * (f n)^2)) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop atTop := by
  have hcubic (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) ≤ 19 * (f n : ℝ) ^ 3 := by
    have hb := h n hn
    have hf : 1 ≤ f n := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at hb
      omega
    have hpow := le_self_pow₀ hf (show 3 ≠ 0 by decide)
    exact_mod_cast (show n ≤ 19 * (f n) ^ 3 by linarith only [hb, hf, hpow])
  refine tendsto_atTop.2 fun C => ?_
  have hlog : ∀ᶠ n : ℕ in atTop, 19 * (C * Real.log n) ^ 3 ≤ (n : ℝ) := by
    have he := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
      (19 * C ^ 3)).def zero_lt_one
    filter_upwards [he.natCast_atTop] with n hn
    simpa only [mul_pow, ← mul_assoc, id_eq, Real.norm_natCast, one_mul] using
      (Real.le_norm_self _).trans hn
  filter_upwards [eventually_ge_atTop 3, hlog] with n hn hl
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  apply (le_div_iff₀ (Real.log_pos hn')).2
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  linarith only [hl, hcubic n hn]

end Erdos126
