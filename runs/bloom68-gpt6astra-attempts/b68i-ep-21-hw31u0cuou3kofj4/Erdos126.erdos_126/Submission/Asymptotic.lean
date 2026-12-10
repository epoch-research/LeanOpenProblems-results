import FormalConjecturesUtil

/-!
# Polynomial growth dominates logarithmic growth

The analytic conclusion needed for the polynomial cardinality bound in Erdős problem 126.
-/

namespace Erdos126

open Filter
open scoped Topology

/-- A polynomial upper bound on `n` in terms of `f n` forces `f n` to grow
faster than `log n`. -/
theorem polynomial_card_bound_tendsto (f : ℕ → ℕ)
    (h : ∀ n, n ≤ 256 * (f n) ^ 9 + 2) :
    Filter.Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hloglim : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 9 / ((n : ℝ) - 2))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, sub_eq_add_neg] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 9 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_atTop.2 fun M => ?_
  have hlim : Tendsto
      (fun n : ℕ => 256 * M ^ 9 * (Real.log (n : ℝ) ^ 9 / ((n : ℝ) - 2)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hloglim.const_mul (256 * M ^ 9)
  filter_upwards [hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1),
    eventually_ge_atTop (3 : ℕ)] with n hsmall hn
  have hn' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hden : 0 < (n : ℝ) - 2 := by linarith
  have hsmall' : 256 * M ^ 9 * Real.log (n : ℝ) ^ 9 / ((n : ℝ) - 2) < 1 := by
    simpa only [mul_div_assoc] using hsmall
  have hlt : 256 * M ^ 9 * Real.log (n : ℝ) ^ 9 < (n : ℝ) - 2 :=
    (div_lt_one hden).mp hsmall'
  by_contra hM
  have hf : (f n : ℝ) ≤ M * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hlog).mp (lt_of_not_ge hM)).le
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ (f n : ℝ)) hf 9
  rw [mul_pow] at hpow
  have hreal : (n : ℝ) ≤ 256 * (f n : ℝ) ^ 9 + 2 := by exact_mod_cast h n
  nlinarith only [hreal, hpow, hlt]

end Erdos126
