import FormalConjecturesUtil

/-! # From the polynomial size bound to the limit -/

open Filter
namespace E126Aux

lemma growth_of_cubic (f : ℕ → ℕ) (h : ∀ n, n ≤ 257 + 16 * f n ^ 3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  let M := max c 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ)^3 / (n:ℝ) < 1 / (32 * M^3) := by
    apply Tendsto.eventually_lt_const (by positivity)
    have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using hlim
  filter_upwards [hsmall, eventually_ge_atTop 514] with n hn hn'
  have hnR : (514 : ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 0 < Real.log (n:ℝ) := Real.log_pos (by linarith)
  have hfR : (n:ℝ) ≤ 257 + 16 * (f n:ℝ)^3 := by exact_mod_cast h n
  apply (le_div_iff₀ hl).2
  apply (mul_le_mul_of_nonneg_right (le_max_left c 1) hl.le).trans
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow]
  have htmp : Real.log (n:ℝ)^3 * (32 * M^3) < n := (div_lt_div_iff₀ hn0 (by positivity)).mp hn |>.trans_le (by simp)
  nlinarith only [htmp, hfR, hnR]

end E126Aux
