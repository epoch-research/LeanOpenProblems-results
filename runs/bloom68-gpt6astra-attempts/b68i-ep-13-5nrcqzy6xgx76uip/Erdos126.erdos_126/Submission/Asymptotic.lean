import Submission.Common

namespace Erdos126Proof

open Filter Topology

/-- A quartic upper bound for the index forces growth faster than its logarithm.
No monotonicity of `f` is required. -/
theorem ratio_tendsto_of_polynomial_bound (f : ℕ → ℕ)
    (hf : ∀ n, n ≤ 2 + 129 * (f n) ^ 4) :
    Filter.Tendsto (fun n => (f n : ℝ) / Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  have hlog : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
  refine tendsto_atTop.2 fun R => ?_
  have hconst : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsmall : Tendsto
      (fun n : ℕ => (2 + 129 * (R * Real.log (n : ℝ)) ^ 4) / (n : ℝ))
      atTop (𝓝 0) := by
    convert hconst.add
      ((hlog.comp tendsto_natCast_atTop_atTop).const_mul (129 * R ^ 4)) using 1 <;>
      simp [mul_pow, add_div, mul_div_assoc, mul_assoc]
  filter_upwards [hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop (2 : ℕ)] with n hn hn2
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hbound : (n : ℝ) ≤ 2 + 129 * (f n : ℝ) ^ 4 := by
    exact_mod_cast hf n
  by_contra hR
  have hlt : (f n : ℝ) < R * Real.log (n : ℝ) :=
    (div_lt_iff₀ hlogpos).mp (lt_of_not_ge hR)
  have hpow : (f n : ℝ) ^ 4 ≤ (R * Real.log (n : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hlt.le 4
  have hsmall' : 2 + 129 * (R * Real.log (n : ℝ)) ^ 4 < (n : ℝ) := by
    simpa using (div_lt_iff₀ hnpos).mp hn
  linarith

end Erdos126Proof
