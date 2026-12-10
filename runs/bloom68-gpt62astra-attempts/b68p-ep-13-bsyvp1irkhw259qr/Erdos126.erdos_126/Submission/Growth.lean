import FormalConjecturesUtil

/-! # Logarithmic growth from the quartic bound in Erdős problem 126 -/

namespace Erdos126

open Filter

theorem growth_of_bound {f : ℕ → ℕ}
    (h : ∀ n, n ≤ 1 + (2 + 2 * f n * (1 + (8 * f n * (f n + 1)) * f n))) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log n) atTop atTop := by
  have hroot (n : ℕ) : (n : ℝ) ^ (4 : ℝ)⁻¹ ≤ 2 * ((f n : ℝ) + 1) := by
    have hn : n ≤ (2 * (f n + 1)) ^ 4 := (h n).trans (by ring_nf; omega)
    rw [Real.rpow_inv_le_iff_of_pos n.cast_nonneg (by positivity) (by norm_num), Real.rpow_ofNat]
    exact_mod_cast hn
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  -- Every fixed multiple of the logarithm is eventually bounded by the fourth root.
  have hsmall := (isLittleO_log_rpow_atTop (show 0 < (4 : ℝ)⁻¹ by norm_num)).natCast_atTop
  filter_upwards [(hsmall.const_mul_left (2 * (b + 1))).eventuallyLE,
    hlog.eventually_ge_atTop 1] with n hn hlogn
  have hmul : 2 * (b + 1) * Real.log n ≤ (n : ℝ) ^ (4 : ℝ)⁻¹ :=
    ((Real.le_norm_self _).trans hn).trans_eq (Real.norm_of_nonneg (by positivity))
  apply (le_div_iff₀ (zero_lt_one.trans_le hlogn)).2
  linarith only [hmul, hroot n, hlogn]

end Erdos126
