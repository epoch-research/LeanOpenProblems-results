import Submission.GPY.ZetaZeroFreeConstants
import Submission.GPY.ContourScale

/-!
# Comparing the zeta strip with the slow Perron contour

At height `H = exp(log(N+1)^(1/64))`, the logarithmic height is at most a
constant times `log(N+1)^(1/64)`.  Therefore a zero-free width of order the
ninth inverse power of that logarithmic height eventually contains the much
narrower leftward displacement `4 / sqrt(log(N+1))`.  These are purely
analytic scale comparisons; the zeta estimates are proved in separate files.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.ZetaContourScale
open GPY.ZetaZeroFreeConstants GPY.ContourScale GPY.ScaleBounds

/-- Integer cutoff safely exceeding twice the contour height. -/
noncomputable def zetaHeightIndex (N : ℕ) : ℕ :=
  ⌈2 * contourHeight 1 N⌉₊ + 2

theorem zetaHeightIndex_pos (N : ℕ) : 1 ≤ zetaHeightIndex N := by
  dsimp [zetaHeightIndex]
  omega

theorem twice_contourHeight_le_index (N : ℕ) :
    2 * contourHeight 1 N ≤ (zetaHeightIndex N : ℝ) - 1 := by
  have h := Nat.le_ceil (2 * contourHeight 1 N)
  dsimp [zetaHeightIndex]
  push_cast
  linarith

/-- The logarithm of the integer cutoff is controlled by the `1/64`-power
of the main logarithmic scale. -/
theorem log_zetaHeightIndex_le (N : ℕ) :
    logScale (zetaHeightIndex N + 1) ≤
      7 * logScale (N + 1) ^ (1 / 64 : ℝ) := by
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let H := contourHeight 1 N
  let M := zetaHeightIndex N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hv : 1 ≤ v := by
    dsimp [v]
    exact Real.one_le_rpow hQ (by norm_num)
  have hH : H = Real.exp v := by dsimp [H, contourHeight, v, Q]; simp
  have hH1 : 1 ≤ H := by rw [hH]; exact Real.one_le_exp (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ 2 * H by positivity)
  have hM : ((M + 1 : ℕ) : ℝ) ≤ 6 * H := by
    dsimp [M, zetaHeightIndex]
    push_cast
    linarith
  have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hlog := Real.log_le_log hMp hM
  rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) (by positivity : H ≠ 0), hH,
    Real.log_exp] at hlog
  have hlog6 : Real.log 6 ≤ 5 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  change 1 + Real.log (((M + 1 : ℕ) : ℝ)) ≤ 7 * v
  nlinarith

/-- A coarser integral-power version convenient for the final contour
logarithmic-derivative bound. -/
theorem log_zetaHeightIndex_pow_le (N : ℕ) :
    logScale (zetaHeightIndex N + 1) ^ 9 ≤
      7 ^ 9 * logScale (N + 1) ^ 9 := by
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hvQ : v ≤ Q := by
    dsimp [v]
    calc
      _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      _ = Q := Real.rpow_one Q
  have hLM : logScale (zetaHeightIndex N + 1) ≤ 7 * Q :=
    (log_zetaHeightIndex_le N).trans (mul_le_mul_of_nonneg_left hvQ (by norm_num))
  have hLM0 : 0 ≤ logScale (zetaHeightIndex N + 1) := by
    have := logScale_ge_one (zetaHeightIndex N + 1)
    linarith
  have h := pow_le_pow_left₀ hLM0 hLM 9
  simpa only [mul_pow] using h

/-- The ninth-power logarithmic zeta strip eventually contains the left
edge of the slow contour. -/
theorem eventually_contourLeft_in_zeta_strip (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop,
      1 - zetaWidth A (logScale (zetaHeightIndex N + 1)) ≤ contourLeft 1 N := by
  let K := zetaK A
  have hK : 2 ≤ K := zetaK_ge_two A hA
  have hKp : 0 < K := by linarith
  have hvtop : Tendsto (fun N : ℕ => logScale (N + 1) ^ (1 / 64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_succ_logScale
  filter_upwards [hvtop.eventually_ge_atTop (8 * K * 7 ^ 9)] with N hlarge
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let LM := logScale (zetaHeightIndex N + 1)
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hv1 : 1 ≤ v := by dsimp [v]; exact Real.one_le_rpow hQ (by norm_num)
  have hvp : 0 < v := by linarith
  have hLM1 : 1 ≤ LM := logScale_ge_one (zetaHeightIndex N + 1)
  have hLMp : 0 < LM := by linarith
  have hLM : LM ≤ 7 * v := log_zetaHeightIndex_le N
  have hLMpow : LM ^ 9 ≤ 7 ^ 9 * v ^ 9 := by
    have h := pow_le_pow_left₀ hLMp.le hLM 9
    simpa only [mul_pow] using h
  have hv22 : 1 ≤ v ^ 22 := one_le_pow₀ hv1
  have hv23 : v ≤ v ^ 23 := by
    have h := mul_le_mul_of_nonneg_left hv22 hvp.le
    calc
      v = v * 1 := by ring
      _ ≤ v * v ^ 22 := h
      _ = v ^ 23 := by rw [pow_succ]; ring
  have hlarge' : 8 * K * 7 ^ 9 ≤ v ^ 23 := hlarge.trans hv23
  have hsqrt : Real.sqrt Q = v ^ 32 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
    norm_num
  have hmain : 8 * K * LM ^ 9 ≤ Real.sqrt Q := by
    calc
      _ ≤ 8 * K * (7 ^ 9 * v ^ 9) :=
        mul_le_mul_of_nonneg_left hLMpow (by positivity)
      _ = (8 * K * 7 ^ 9) * v ^ 9 := by ring
      _ ≤ v ^ 23 * v ^ 9 := mul_le_mul_of_nonneg_right hlarge' (by positivity)
      _ = v ^ 32 := by rw [← pow_add]
      _ = Real.sqrt Q := hsqrt.symm
  have hsqrtp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQp
  have hden : 0 < 2 * K * LM ^ 9 := by positivity
  have hwidth : 4 / Real.sqrt Q ≤ (2 * K * LM ^ 9)⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hsqrtp hden).2
    nlinarith
  change 1 - zetaWidth A LM ≤ 1 - 4 * 1 / Real.sqrt Q
  dsimp [zetaWidth] at *
  linarith

#print axioms zetaHeightIndex_pos
#print axioms twice_contourHeight_le_index
#print axioms log_zetaHeightIndex_le
#print axioms log_zetaHeightIndex_pow_le
#print axioms eventually_contourLeft_in_zeta_strip
end GPY.ZetaContourScale
