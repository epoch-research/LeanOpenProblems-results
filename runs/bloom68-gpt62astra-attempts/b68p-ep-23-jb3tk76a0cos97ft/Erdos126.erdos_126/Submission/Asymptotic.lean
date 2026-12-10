import FormalConjecturesUtil

/-! # Logarithmic growth comparison from a cubic bound -/

open Filter

namespace E126

theorem cubic_implies_limit (f : ℕ → ℕ) (h : ∀ n : ℕ, n ≤ 20 * (f n + 1) ^ 3) :
    Tendsto (fun n : ℕ => f n / Real.log n) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  -- Every constant multiple of (log n)^3 is eventually bounded by n.
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
    (20 * (b + 1) ^ 3)).natCast_atTop.eventuallyLE
  filter_upwards [hsmall, hlog.eventually_ge_atTop 1] with n hn hl
  have hlower : 20 * ((b + 1) * Real.log n) ^ 3 ≤ n := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, mul_pow, mul_assoc] using hn
  have hupper : (n : ℝ) ≤ 20 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast h n
  have hmul : (b + 1) * Real.log n ≤ (f n : ℝ) + 1 :=
    (show Odd 3 by decide).pow_le_pow.mp <|
      (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 20)).mp (hlower.trans hupper)
  apply (le_div_iff₀ (zero_lt_one.trans_le hl)).2
  linarith only [hmul, hl]

end E126
