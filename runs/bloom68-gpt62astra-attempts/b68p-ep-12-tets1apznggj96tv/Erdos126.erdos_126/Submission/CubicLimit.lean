import FormalConjecturesUtil

/-! # Logarithmic growth from a cubic bound for Erdős problem 126 -/

namespace Erdos126Aux

open Filter

theorem cubic_limit (f : ℕ → ℕ) (h : ∀ n, n ≤ 64 * (f n + 1)^3) :
    Tendsto (fun n => f n / Real.log n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hsmall := (Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left (64 * (b + 1)^3)
  filter_upwards [hsmall.eventuallyLE.natCast_atTop,
    (Real.tendsto_log_atTop.eventually_ge_atTop 1).natCast_atTop] with n hn hlog
  have hlower : 64 * (b + 1)^3 * Real.log n ^ 3 ≤ (n : ℝ) := by
    simpa only [id_eq, Real.norm_natCast] using (Real.le_norm_self _).trans hn
  have hupper : (n : ℝ) ≤ 64 * ((f n : ℝ) + 1)^3 := by exact_mod_cast h n
  have hcube : ((b + 1) * Real.log n)^3 ≤ ((f n : ℝ) + 1)^3 := by
    rw [mul_pow]
    linarith only [hlower, hupper]
  have hle := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hcube
  apply (le_div_iff₀ (zero_lt_one.trans_le hlog)).2
  linarith only [hle, hlog]

end Erdos126Aux
