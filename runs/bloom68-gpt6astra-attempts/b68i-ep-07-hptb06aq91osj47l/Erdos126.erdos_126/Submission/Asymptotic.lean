import FormalConjecturesUtil

/-!
# A polynomial lower bound dominates the logarithm

This file is independent of the combinatorial estimates for Erdős 126.
-/

open Filter
open scoped Topology

namespace Erdos126Proof

/-- A polynomial bound on the index forces `f n / log n` to tend to infinity.
The coefficient may be any nonnegative real number, and the additive constant
may be any real number. No positivity assumption on the exponent is needed:
when the exponent is zero, the bound on all indices is impossible. -/
theorem tendsto_div_log_of_polynomial_bound_general (f : ℕ → ℕ)
    (C K : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, (n : ℝ) ≤ C * (f n : ℝ) ^ k + K) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ k / (n : ℝ))
      atTop (𝓝 0) := by
    have hlog' : Asymptotics.IsLittleO atTop
        (fun x : ℝ => Real.log x ^ k) (fun x : ℝ => x) := by
      simpa only [Real.rpow_natCast, Real.rpow_one] using
        (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) zero_lt_one)
    exact hlog'.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hconst : Tendsto (fun n : ℕ => K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro b
  have hsmall : Tendsto
      (fun n : ℕ => C * b ^ k * (Real.log (n : ℝ) ^ k / (n : ℝ)) + K / (n : ℝ))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hlog.const_mul (C * b ^ k)).add hconst
  filter_upwards [hsmall.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    eventually_ge_atTop (2 : ℕ)] with n hsmalln hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hnlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  by_contra hb
  have hf : (f n : ℝ) ≤ b * Real.log (n : ℝ) :=
    ((div_lt_iff₀ hnlog).mp (lt_of_not_ge hb)).le
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (f n) : (0 : ℝ) ≤ (f n : ℝ)) hf k
  have hnlarge : (n : ℝ) ≤ C * b ^ k * Real.log (n : ℝ) ^ k + K := by
    calc
      (n : ℝ) ≤ C * (f n : ℝ) ^ k + K := h n
      _ ≤ C * (b * Real.log (n : ℝ)) ^ k + K :=
        add_le_add (mul_le_mul_of_nonneg_left hpow hC) le_rfl
      _ = C * b ^ k * Real.log (n : ℝ) ^ k + K := by rw [mul_pow, ← mul_assoc]
  have hnsmall : C * b ^ k * Real.log (n : ℝ) ^ k + K < (n : ℝ) := by
    apply (div_lt_one hn0).mp
    simpa only [add_div, mul_div_assoc] using hsmalln
  exact (not_lt_of_ge hnlarge) hnsmall

/-- The polynomial bound used for the Erdős 126 application. -/
theorem tendsto_div_log_of_polynomial_bound (f : ℕ → ℕ)
    (h : ∀ n : ℕ, n ≤ 289 * (f n) ^ 5 + 2) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  apply tendsto_div_log_of_polynomial_bound_general f 289 2 5 (by norm_num)
  intro n
  exact_mod_cast h n

end Erdos126Proof
