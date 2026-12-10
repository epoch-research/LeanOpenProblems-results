import FormalConjecturesUtil

/-!
# Growth from a cubic bound

Eventually `n ≥ 2`, so the cubic bound gives `n ^ (1/3) ≤ 4 * f n`.
This cube root eventually dominates every fixed multiple of `log n`.
-/

namespace Erdos126.Smooth

open Filter

theorem tendsto_of_cubic {f : ℕ → ℕ} (h : ∀ᶠ n in atTop, n ≤ 1 + 16 * (f n) ^ 3) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hsmall := (isLittleO_log_rpow_atTop (by norm_num : 0 < (3 : ℝ)⁻¹)).natCast_atTop
  filter_upwards [h, eventually_ge_atTop 2, (hsmall.const_mul_left (4 * b)).bound one_pos]
    with n hn hn₂ hlog
  have hroot : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 4 * (f n : ℝ) := by
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num), Real.rpow_ofNat]
    exact_mod_cast (show n ≤ (4 * f n) ^ 3 by nlinarith only [hn, hn₂])
  have hbound : 4 * b * Real.log n ≤ (n : ℝ) ^ (3 : ℝ)⁻¹ := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      using hlog
  apply (le_div_iff₀ (Real.log_pos (Nat.one_lt_cast.mpr hn₂))).2
  linarith only [hbound, hroot]

end Erdos126.Smooth
