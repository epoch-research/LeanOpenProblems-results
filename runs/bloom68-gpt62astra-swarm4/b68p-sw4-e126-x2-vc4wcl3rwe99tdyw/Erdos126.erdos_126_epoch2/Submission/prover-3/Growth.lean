import FormalConjecturesUtil

/-! # A polynomial lower bound dominates the logarithm -/

open Filter

namespace Erdos126

/-- A bound of the shape `n ≤ 1 + 256 * (f n + 1)^6` gives the required growth. -/
theorem tendsto_of_sixth_power_bound (f : ℕ → ℕ)
    (hf : ∀ n : ℕ, 3 ≤ n → (n : ℝ) ≤ 1 + 256 * ((f n : ℝ) + 1)^6) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.mpr fun c => ?_
  let K := max c 1 + 1
  have hK : 0 < K := by have := le_max_right c (1 : ℝ); dsimp [K]; linarith
  have hd : 0 < 256 * K^6 := by positivity
  have hsmall : ∀ᶠ n : ℕ in atTop, (Real.log n)^6 / ((n : ℝ) - 1) < 1 / (256 * K^6) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 6 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, sub_eq_add_neg] using ht.eventually_lt_const (one_div_pos.mpr hd)
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 1
  filter_upwards [eventually_ge_atTop 3, hsmall, hlog] with n hn hsmall hlog
  change 1 ≤ Real.log n at hlog
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall' := (div_lt_div_iff₀ (by linarith : (0 : ℝ) < n - 1) hd).mp hsmall
  by_contra! hlow
  have he := (div_lt_iff₀ (by linarith : 0 < Real.log n)).mp hlow
  have hk : (f n : ℝ) + 1 ≤ K * Real.log n := by
    have := mul_le_mul_of_nonneg_right (le_max_left c 1) (by linarith : 0 ≤ Real.log n)
    dsimp [K]
    linarith
  have hk' : ((f n : ℝ) + 1)^6 ≤ (K * Real.log n)^6 := by gcongr
  rw [mul_pow] at hk'
  linarith [hf n hn]

end Erdos126
