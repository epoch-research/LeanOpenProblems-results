import FormalConjecturesUtil

/-!
# Growth beyond the logarithm from a polynomial bound

The only input is a polynomial upper bound on the argument in terms of a
natural-valued function.  No number-theoretic definitions are needed.
-/

namespace Erdos126Aux

open Filter
open scoped Topology

/-- A function satisfying the polynomial bound arising in Erdős problem 126
 grows faster than the logarithm. -/
theorem tendsto_div_log_atTop_of_polynomial_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 1 + 5 * (f n + 2) ^ 6) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hpow : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ 6 / (n : ℝ))
      atTop (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 6)).tendsto_div_nhds_zero.comp hcast
  refine tendsto_atTop.2 fun b => ?_
  have hsmall : Tendsto (fun n : ℕ =>
      1 / (n : ℝ) + (5 * (b + 2) ^ 6) * (Real.log (n : ℝ) ^ 6 / (n : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add
        (hpow.const_mul (5 * (b + 2) ^ 6))
  filter_upwards [hlog.eventually_ge_atTop 1, hcast.eventually_gt_atTop 0,
    hsmall.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with n hlogn hn hsmalln
  have hlogpos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn
  have hsmalln' : 1 + 5 * (b + 2) ^ 6 * Real.log (n : ℝ) ^ 6 < (n : ℝ) := by
    apply (div_lt_one hn).mp
    simpa only [add_div, mul_div_assoc] using hsmalln
  rw [le_div_iff₀ hlogpos]
  by_contra! h
  have hbase : (f n : ℝ) + 2 ≤ (b + 2) * Real.log (n : ℝ) := by
    nlinarith
  have hbound : (n : ℝ) ≤ 1 + 5 * (b + 2) ^ 6 * Real.log (n : ℝ) ^ 6 := by
    calc
      (n : ℝ) ≤ 1 + 5 * ((f n : ℝ) + 2) ^ 6 := by exact_mod_cast hf n
      _ ≤ 1 + 5 * ((b + 2) * Real.log (n : ℝ)) ^ 6 := by
        gcongr
      _ = 1 + 5 * (b + 2) ^ 6 * Real.log (n : ℝ) ^ 6 := by
        rw [mul_pow, mul_assoc]
  exact (not_lt_of_ge hbound) hsmalln'

end Erdos126Aux
