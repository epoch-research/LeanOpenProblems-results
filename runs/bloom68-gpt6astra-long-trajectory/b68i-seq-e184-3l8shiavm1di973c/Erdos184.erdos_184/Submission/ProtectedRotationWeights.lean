import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Exact logarithmic degree prices and adaptive threshold estimates

These real inequalities are independent of the graph construction. The price
is exactly `1/log(exp 1 + d - 2) - 1/log(exp 1 + d)`. Its lower bound is proved
from `log t ≤ t - 1`, without a numerical approximation or an analytic axiom.
The threshold estimates use the eighth nonnegative term of the exponential
series to certify the constant `32` uniformly, not just at one sampled point.
-/

set_option autoImplicit false

namespace ProtectedRotation

open Real

/-- Exact two-degree potential drop, as a real-variable function. -/
noncomputable def degreePrice (d : ℝ) : ℝ :=
  1 / Real.log (Real.exp 1 + d - 2) - 1 / Real.log (Real.exp 1 + d)

/-- Original-degree vertex price. -/
noncomputable def degreeWeight (d : ℕ) : ℝ := degreePrice d

/-- Reciprocal-derivative scale of the degree price. -/
noncomputable def priceScale (x : ℝ) : ℝ :=
  (Real.exp 1 + x) * (Real.log (Real.exp 1 + x)) ^ 2

theorem priceScale_pos {x : ℝ} (hx : 0 ≤ x) : 0 < priceScale x := by
  have he := Real.exp_one_gt_two
  have hl : 0 < Real.log (Real.exp 1 + x) := Real.log_pos (by linarith)
  exact mul_pos (by linarith) (sq_pos_of_pos hl)

theorem priceScale_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    priceScale x ≤ priceScale y := by
  have he := Real.exp_one_gt_two
  have hlx : 0 ≤ Real.log (Real.exp 1 + x) := Real.log_nonneg (by linarith)
  have hly : 0 ≤ Real.log (Real.exp 1 + y) := Real.log_nonneg (by linarith)
  have hlog : Real.log (Real.exp 1 + x) ≤ Real.log (Real.exp 1 + y) :=
    Real.log_le_log (by linarith) (by linarith)
  exact mul_le_mul (by linarith) ((sq_le_sq₀ hlx hly).mpr hlog)
    (sq_nonneg _) (by linarith)

/-- Exact elementary lower bound for the price, with the unchanged degree. -/
theorem degreePrice_lower {d : ℝ} (hd : 2 ≤ d) : 2 / priceScale d ≤ degreePrice d := by
  let b := Real.exp 1 + d
  let c := Real.exp 1 + d - 2
  have he := Real.exp_one_gt_two
  have hb : 0 < b := by dsimp [b]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hlb : 0 < Real.log b := Real.log_pos (by dsimp [b]; linarith)
  have hlc : 0 < Real.log c := Real.log_pos (by dsimp [c]; linarith)
  have hl : Real.log c ≤ Real.log b := Real.log_le_log hc (by dsimp [b, c]; linarith)
  have hratio : c / b - 1 = -(2 / b) := by
    dsimp [b, c]
    field_simp
    ring
  have hlog := Real.log_le_sub_one_of_pos (div_pos hc hb)
  rw [Real.log_div hc.ne' hb.ne', hratio] at hlog
  have hgap : 2 / b ≤ Real.log b - Real.log c := by linarith
  have hmul : Real.log c * Real.log b ≤ Real.log b * Real.log b :=
    mul_le_mul_of_nonneg_right hl hlb.le
  change 2 / (b * (Real.log b) ^ 2) ≤ 1 / Real.log c - 1 / Real.log b
  calc
    2 / (b * (Real.log b) ^ 2) = (2 / b) / (Real.log b * Real.log b) := by rw [div_div, pow_two]
    _ ≤ (Real.log b - Real.log c) / (Real.log b * Real.log b) :=
      div_le_div_of_nonneg_right hgap (mul_self_nonneg _)
    _ ≤ (Real.log b - Real.log c) / (Real.log c * Real.log b) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (mul_pos hlc hlb) hmul
    _ = 1 / Real.log c - 1 / Real.log b := by
      field_simp

theorem degreePrice_pos {d : ℝ} (hd : 2 ≤ d) : 0 < degreePrice d :=
  lt_of_lt_of_le (div_pos (by norm_num) (priceScale_pos (by linarith))) (degreePrice_lower hd)

theorem degreeWeight_pos {d : ℕ} (hd : 2 ≤ d) : 0 < degreeWeight d := by
  apply degreePrice_pos
  exact_mod_cast hd

/-- A low-degree label has at least the threshold price. -/
theorem degreePrice_lower_at {d H : ℝ} (hd : 2 ≤ d) (hdH : d ≤ H) :
    2 / priceScale H ≤ degreePrice d :=
  (div_le_div_of_nonneg_left (by norm_num) (priceScale_pos (by linarith))
    (priceScale_mono (by linarith) hdH)).trans (degreePrice_lower hd)

/-- Uniform exponential estimate for every real `z ≥ 32`. -/
theorem exp_half_ge_twentyfour_sq {z : ℝ} (hz : 32 ≤ z) :
    24 * z ^ 2 ≤ Real.exp (z / 2) := by
  have hpow : (32 : ℝ) ^ 6 ≤ z ^ 6 := pow_le_pow_left₀ (by norm_num) hz 6
  have hmul := mul_le_mul_of_nonneg_right hpow (sq_nonneg z)
  have hterm := Real.pow_div_factorial_le_exp (z / 2) (by linarith) 8
  norm_num at hpow hterm
  have hpoly : 24 * z ^ 2 ≤ (z / 2) ^ 8 / 40320 := by
    nlinarith [sq_nonneg z]
  exact hpoly.trans hterm

/-- Adaptive degree threshold from the complete original support order. -/
noncomputable def quantileThreshold (M : ℝ) : ℝ := M / (24 * (Real.log M) ^ 2)

/-- All analytic estimates used by the quarter-density selection, with the
fixed constants `24`, `12`, `96` and the fixed cutoff `exp 32`. -/
theorem quantileThreshold_estimates {M : ℝ} (hM : Real.exp 32 ≤ M) :
    2 ≤ quantileThreshold M ∧
    priceScale (quantileThreshold M) ≤ M / 12 ∧
    M ≤ 96 * quantileThreshold M * (Real.log (quantileThreshold M)) ^ 2 := by
  have hMpos : 0 < M := (Real.exp_pos 32).trans_le hM
  have hz : 32 ≤ Real.log M := (Real.le_log_iff_exp_le hMpos).mpr hM
  have hzpos : 0 < Real.log M := by linarith
  have hden : 0 < 24 * (Real.log M) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hzpos)
  have ha : 0 < quantileThreshold M := div_pos hMpos hden
  have hexp := exp_half_ge_twentyfour_sq hz
  have he : 0 < Real.exp (Real.log M / 2) := Real.exp_pos _
  have hexpSq : Real.exp (Real.log M / 2) * Real.exp (Real.log M / 2) = M := by
    rw [← Real.exp_add, show Real.log M / 2 + Real.log M / 2 = Real.log M by ring,
      Real.exp_log hMpos]
  have hexpa : Real.exp (Real.log M / 2) ≤ quantileThreshold M := by
    apply (le_div_iff₀ hden).mpr
    calc
      Real.exp (Real.log M / 2) * (24 * (Real.log M) ^ 2) ≤
          Real.exp (Real.log M / 2) * Real.exp (Real.log M / 2) :=
        mul_le_mul_of_nonneg_left hexp he.le
      _ = M := hexpSq
  have hEa : Real.exp 1 ≤ quantileThreshold M :=
    ((Real.exp_le_exp.mpr (by linarith) : Real.exp 1 ≤ Real.exp (Real.log M / 2))).trans hexpa
  have ha2 : 2 ≤ quantileThreshold M := Real.exp_one_gt_two.le.trans hEa
  have hlog : Real.log M ≤ 2 * Real.log (quantileThreshold M) := by
    have := (Real.le_log_iff_exp_le ha).mpr hexpa
    linarith
  have hlogapos : 0 ≤ Real.log (quantileThreshold M) := Real.log_nonneg (by linarith)
  have hid : 24 * quantileThreshold M * (Real.log M) ^ 2 = M := by
    unfold quantileThreshold
    field_simp
  have htwoa : 2 * quantileThreshold M ≤ M := by
    have hzsq : 2 ≤ 24 * (Real.log M) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hzsq ha.le]
  have hsum : Real.exp 1 + quantileThreshold M ≤ M := by linarith
  have hlogsum : Real.log (Real.exp 1 + quantileThreshold M) ≤ Real.log M :=
    Real.log_le_log (by positivity) hsum
  have hlogsumpos : 0 ≤ Real.log (Real.exp 1 + quantileThreshold M) :=
    Real.log_nonneg (by have := Real.exp_one_gt_two; linarith)
  have hscale : priceScale (quantileThreshold M) ≤ M / 12 := by
    calc
      priceScale (quantileThreshold M) ≤ (2 * quantileThreshold M) * (Real.log M) ^ 2 :=
        mul_le_mul (by linarith) ((sq_le_sq₀ hlogsumpos hzpos.le).mpr hlogsum)
          (sq_nonneg _) (by positivity)
      _ = M / 12 := by linarith [hid]
  have hbound : M ≤ 96 * quantileThreshold M * (Real.log (quantileThreshold M)) ^ 2 := by
    have hsq : (Real.log M) ^ 2 ≤ (2 * Real.log (quantileThreshold M)) ^ 2 :=
      (sq_le_sq₀ hzpos.le (by positivity)).mpr hlog
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 24 * quantileThreshold M by positivity)
    nlinarith [hid]
  exact ⟨ha2, hscale, hbound⟩

/-- The last bound remains valid at the actual minimum degree of the selected
pool, rather than at an externally frozen scale. -/
theorem mul_log_sq_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * (Real.log x) ^ 2 ≤ y * (Real.log y) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hlx := Real.log_nonneg hx
  have hly := Real.log_nonneg (hx.trans hxy)
  exact mul_le_mul hxy ((sq_le_sq₀ hlx hly).mpr (Real.log_le_log hxpos hxy))
    (sq_nonneg _) (by linarith)

theorem two_le_degree_cutoff : 2 ≤ ⌈Real.exp 32⌉₊ := by
  have he : (2 : ℝ) ≤ Real.exp 32 := Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num))
  have hc := Nat.le_ceil (Real.exp 32)
  exact_mod_cast he.trans hc

end ProtectedRotation
