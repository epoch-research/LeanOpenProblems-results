import Mathlib

/-! The numerical envelope for the sum of dyadic far-family column means. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Layout
open Real Filter

/-- The archive, active-length, and target-scale assumptions for one far-stage column. -/
theorem eventually_far_column_envelope : ∀ᶠ t : ℝ in atTop, ∀ n D k : ℕ,
    (16:ℝ)^k ≤ t → Real.log n ≤ 2*t → t^(0.8:ℝ) ≤ Real.log D →
    ((Nat.log 2 n + 1 : ℕ):ℝ) * 2 * (16:ℝ)^k * √(6*(3+Real.log n)) / √(D:ℝ) ≤ exp (-(t^(0.6:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), (tendsto_rpow_atTop (y:=(0.2:ℝ)) (by norm_num)).eventually_ge_atTop 100] with t ht ht'
  intro n D k hk hn hD
  have ht0 : 0 < t := by linarith
  have Hlog := Real.natLog_le_logb n 2
  change (Nat.log 2 n:ℝ) ≤ log n / log 2 at Hlog
  have h2 : (1/2:ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have hN : ((Nat.log 2 n + 1:ℕ):ℝ) ≤ 5*t := by
    push_cast
    have H := (le_div_iff₀ (by linarith : 0<log 2)).1 Hlog
    nlinarith [mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (Nat.log 2 n) : 0≤(Nat.log 2 n:ℝ))]
  have hroot : √(6*(3+log n)) ≤ 6*t := by
    apply sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (t-1)]
  have hnum : ((Nat.log 2 n+1:ℕ):ℝ)*2*(16:ℝ)^k*√(6*(3+log n)) ≤ 60*t^3 := by
    calc
      _ ≤ (5*t)*2*t*(6*t) := by gcongr
      _ = _ := by ring
  have hDP : 0 < (D:ℝ) := by
    cases D with
    | zero => simp at hD; exact False.elim ((rpow_pos_of_pos ht0 _).not_ge hD)
    | succ => positivity
  refine (div_le_div_of_nonneg_right hnum (sqrt_nonneg _)).trans ?_
  rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_div (by positivity) (by positivity),
    log_sqrt hDP.le, log_mul (by positivity) (by positivity), log_pow]
  have ht6 : t^(0.2:ℝ) ≤ t^(0.6:ℝ) := rpow_le_rpow_of_exponent_le ht (by norm_num)
  have ht8 : t^(0.6:ℝ) * t^(0.2:ℝ) = t^(0.8:ℝ) := by rw [← rpow_add ht0]; norm_num
  have hlog := log_le_rpow_div ht0.le (show (0:ℝ)<0.2 by norm_num)
  have H := mul_le_mul_of_nonneg_left ht' (rpow_nonneg ht0.le 0.6)
  rw [ht8] at H
  norm_num1 at H hD hlog ht' ht6 ⊢
  linarith [log_le_self (show (0:ℝ)≤60 by norm_num)]

end E66.Layout
