import FormalConjecturesUtil

/-! A logarithmic growth consequence of the cubic bound for Erdős problem 126. -/

open Filter

namespace Erdos126

/-- A cubic bound on `n` in terms of `f n + 1` forces `f n` to outgrow `log n`. -/
theorem limit_of_cubic_bound (f : ℕ → ℕ) (hb : ∀ n : ℕ, n ≤ 66 * (f n + 1)^3) :
    Tendsto (fun n : ℕ => (f n : ℝ) / Real.log (n : ℝ)) atTop atTop := by
  have hroot (n : ℕ) : (n : ℝ) ^ (3 : ℝ)⁻¹ ≤ 5 * ((f n : ℝ) + 1) := by
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
      Real.rpow_ofNat, mul_pow]
    exact_mod_cast (hb n).trans (Nat.mul_le_mul_right _ (show 66 ≤ 5 ^ 3 by decide))
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b => ?_
  -- The cube root eventually dominates even `5 * (b + 1) * log n`.
  have h := ((isLittleO_log_rpow_atTop (r := (3 : ℝ)⁻¹) (by norm_num)).const_mul_left
    (5 * (b + 1))).eventuallyLE
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hlog.eventually_ge_atTop 1] with n hn h₁
  have hle : 5 * (b + 1) * Real.log n ≤ (n : ℝ) ^ (3 : ℝ)⁻¹ := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn
  change 1 ≤ Real.log (n : ℝ) at h₁
  apply (le_div_iff₀ (by linarith : 0 < Real.log (n : ℝ))).2
  linarith [hle.trans (hroot n)]

end Erdos126
