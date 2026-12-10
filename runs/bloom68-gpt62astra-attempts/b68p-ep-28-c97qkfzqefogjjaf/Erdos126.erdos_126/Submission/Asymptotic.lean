import FormalConjecturesUtil

/-! # Logarithmic growth from the cubic bound in Erdős problem 126 -/

namespace Erdos126

open Filter

theorem tendsto_of_cubic_bound (f : ℕ → ℕ) (h : ∀ n, n ≤ 100 * (f n + 1) ^ 3) :
    Filter.Tendsto (fun n => (f n : ℝ) / Real.log n) Filter.atTop Filter.atTop := by
  refine tendsto_atTop.2 fun b => ?_
  -- The scaled cube of the logarithm is eventually bounded by n.
  have hsmall := ((Real.isLittleO_pow_log_id_atTop (n := 3)).const_mul_left
    (100 * (b + 1) ^ 3)).natCast_atTop.eventuallyLE
  filter_upwards [hsmall, (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hlog
  change 1 ≤ Real.log n at hlog
  change ‖100 * (b + 1) ^ 3 * Real.log n ^ 3‖ ≤ ‖(n : ℝ)‖ at hn
  rw [Real.norm_natCast, Real.norm_eq_abs] at hn
  have hc : (n : ℝ) ≤ 100 * ((f n : ℝ) + 1) ^ 3 := by exact_mod_cast h n
  have hroot : (b + 1) * Real.log n ≤ (f n : ℝ) + 1 := by
    apply (show Odd (3 : ℕ) from ⟨1, rfl⟩).pow_le_pow.mp
    linarith only [(le_abs_self _).trans (hn.trans hc)]
  apply (le_div_iff₀ (zero_lt_one.trans_le hlog)).2
  linarith only [hroot, hlog]

end Erdos126
