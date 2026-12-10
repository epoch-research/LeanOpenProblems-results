import Submission.Proof66.Research.Profile

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos66Profile
open Filter Real

theorem w_le_gaussian : ∀ᶠ n in atTop, w n ≤ 2*Real.sqrt (Real.log n/n) := by
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1
  filter_upwards [hL, eventually_ge_atTop 1] with n hl h1
  have hn : (0:ℝ)<n := by exact_mod_cast h1
  change 1 ≤ Real.log (n:ℝ) at hl
  have hh : h n ≤ 4 * Real.log n := by
    have hz : 0 ≤ 2 / ((n:ℝ)+1) := by positivity
    linarith only [h_le_harmonic n,harmonic_le_one_add_log n,hz,hl]
  have hb : (n:ℝ)*(b n)^2 ≤ 1 := by nlinarith [b_sq n,sq_nonneg (b n)]
  have hsq : (w n)^2 ≤ 4 * Real.log n / n := by
    rw [le_div_iff₀ hn, w, mul_pow, Real.sq_sqrt (h_nonneg _)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (h_nonneg n), hh]
  have hrad : 0 ≤ log (n:ℝ) / n := div_nonneg (by linarith only [hl]) hn.le
  have ht : (0:ℝ) ≤ sqrt (log n/n) := sqrt_nonneg _
  have hz := Real.sq_sqrt hrad
  apply (sq_le_sq₀ (w_nonneg _) (by positivity : 0 ≤ 2 * sqrt (log n/n))).mp
  rw [mul_pow,hz]; apply hsq.trans_eq; ring

end Erdos66Profile
