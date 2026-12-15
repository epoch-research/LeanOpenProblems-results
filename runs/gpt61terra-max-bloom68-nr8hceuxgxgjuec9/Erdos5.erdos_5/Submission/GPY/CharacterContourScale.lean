import Submission.GPY.ZetaContourScale
import Submission.GPY.CharacterConvolution

/-!
# Contour scales for logarithmically bounded character moduli

For moduli `q ≤ log(N)^D`, one common integer cutoff of size roughly
`log(N)^(2D) exp(log(N)^(1/64))` suffices for the uniform character bounds.
Its logarithm is still `O_D(log(N)^(1/64))`, so the inverse ninth-power strip
contains the slow Perron contour eventually.
-/

open Complex Real Set Filter
open scoped Topology
set_option maxHeartbeats 10000000
namespace GPY.CharacterContourScale
open GPY.ZetaZeroFreeConstants GPY.ContourScale GPY.ScaleBounds

/-- A common cutoff for all characters in a logarithmic conductor range. -/
noncomputable def characterHeightIndex (D N : ℕ) : ℕ :=
  ⌈logScale (N + 1) ^ (2 * D) * (3 + 2 * contourHeight 1 N)⌉₊ + 1

/-- A simple coefficient in the logarithmic cutoff bound. -/
noncomputable def characterLogConstant (D : ℕ) : ℝ := 9 + 128 * (D : ℝ)

theorem characterLogConstant_ge_one (D : ℕ) : 1 ≤ characterLogConstant D := by
  dsimp [characterLogConstant]
  have := Nat.cast_nonneg (α := ℝ) D
  linarith

theorem characterHeightIndex_pos (D N : ℕ) : 1 ≤ characterHeightIndex D N := by
  dsimp [characterHeightIndex]
  omega

/-- The cutoff dominates the character parameter for every modulus in the
specified logarithmic range and every height on the contour. -/
theorem character_cutoff_le_index (D N q : ℕ)
    (hq : (q : ℝ) ≤ logScale (N + 1) ^ D) (t : ℝ)
    (ht : |t| ≤ contourHeight 1 N) :
    (q : ℝ) ^ 2 * (3 + 2 * |t|) ≤ (characterHeightIndex D N : ℝ) := by
  let Q := logScale (N + 1)
  let H := contourHeight 1 N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQ0 : 0 ≤ Q := by linarith
  have hqpow : (q : ℝ) ^ 2 ≤ Q ^ (2 * D) := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q) hq 2
    have he : (Q ^ D) ^ 2 = Q ^ (2 * D) := by rw [← pow_mul]; congr 1; omega
    rwa [he] at h
  have ht0 : 0 ≤ 3 + 2 * |t| := by positivity
  have hH0 : 0 ≤ 3 + 2 * H := by
    have := Real.exp_pos (logScale (N + 1) ^ (1 / 64 : ℝ))
    dsimp [H, contourHeight]
    positivity
  have hproduct : (q : ℝ) ^ 2 * (3 + 2 * |t|) ≤ Q ^ (2 * D) * (3 + 2 * H) :=
    mul_le_mul hqpow (by linarith) ht0 (pow_nonneg hQ0 _)
  have hceil := Nat.le_ceil (Q ^ (2 * D) * (3 + 2 * H))
  dsimp [characterHeightIndex]
  push_cast
  linarith

/-- The logarithmic height of the common cutoff grows no faster than a
constant multiple of the `1/64`-power of the main logarithm. -/
theorem log_characterHeightIndex_le (D N : ℕ) :
    logScale (characterHeightIndex D N + 1) ≤
      characterLogConstant D * logScale (N + 1) ^ (1 / 64 : ℝ) := by
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let H := contourHeight 1 N
  let P := Q ^ (2 * D)
  let M := characterHeightIndex D N
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hv : 1 ≤ v := by dsimp [v]; exact Real.one_le_rpow hQ (by norm_num)
  have hP : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ hQ
  have hPp : 0 < P := by linarith
  have hH : H = Real.exp v := by dsimp [H, contourHeight, v, Q]; simp
  have hH1 : 1 ≤ H := by rw [hH]; exact Real.one_le_exp (by linarith)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ P * (3 + 2 * H) by positivity)
  have hM : ((M + 1 : ℕ) : ℝ) ≤ 8 * P * H := by
    change (((⌈P * (3 + 2 * H)⌉₊ + 1 + 1 : ℕ) : ℝ)) ≤ 8 * P * H
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hH1)]
  have hMp : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
  have hlog := Real.log_le_log hMp hM
  rw [Real.log_mul (by positivity : (8 * P : ℝ) ≠ 0) (by positivity : H ≠ 0),
    Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hPp.ne', hH, Real.log_exp] at hlog
  have hlog8 : Real.log 8 ≤ 7 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    linarith
  have hlogQ : Real.log Q ≤ 64 * v := by
    have h := Real.log_le_rpow_div hQp.le (by norm_num : (0 : ℝ) < 1 / 64)
    change Real.log Q ≤ v / (1 / 64 : ℝ) at h
    linarith
  have hlogP : Real.log P = (2 * (D : ℝ)) * Real.log Q := by
    dsimp [P]
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlogP] at hlog
  change 1 + Real.log (((M + 1 : ℕ) : ℝ)) ≤ characterLogConstant D * v
  have hD : 0 ≤ (D : ℝ) := Nat.cast_nonneg D
  have hDlog := mul_le_mul_of_nonneg_left hlogQ (show 0 ≤ 2 * (D : ℝ) by positivity)
  dsimp [characterLogConstant]
  nlinarith

/-- Integral-power consequence of the logarithmic cutoff bound. -/
theorem log_characterHeightIndex_pow_le (D N : ℕ) :
    logScale (characterHeightIndex D N + 1) ^ 9 ≤
      characterLogConstant D ^ 9 * logScale (N + 1) ^ 9 := by
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let C := characterLogConstant D
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hC : 1 ≤ C := characterLogConstant_ge_one D
  have hvQ : v ≤ Q := by
    dsimp [v]
    calc
      _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      _ = Q := Real.rpow_one Q
  have hLM : logScale (characterHeightIndex D N + 1) ≤ C * Q :=
    (log_characterHeightIndex_le D N).trans (mul_le_mul_of_nonneg_left hvQ (by linarith))
  have hLM0 : 0 ≤ logScale (characterHeightIndex D N + 1) := by
    have := logScale_ge_one (characterHeightIndex D N + 1)
    linarith
  have h := pow_le_pow_left₀ hLM0 hLM 9
  simpa only [mul_pow] using h

/-- A general comparison: if a cutoff's logarithm is bounded by
`C log(N)^(1/64)`, the ninth-power strip contains the contour. -/
theorem eventually_contourLeft_in_strip_of_log_bound (M : ℕ → ℕ) (C : ℝ) (hC : 1 ≤ C)
    (hlog : ∀ N : ℕ, logScale (M N + 1) ≤ C * logScale (N + 1) ^ (1 / 64 : ℝ))
    (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop,
      1 - zetaWidth A (logScale (M N + 1)) ≤ contourLeft 1 N := by
  let K := zetaK A
  have hK : 2 ≤ K := zetaK_ge_two A hA
  have hKp : 0 < K := by linarith
  have hCp : 0 < C := by linarith
  have hvtop : Tendsto (fun N : ℕ => logScale (N + 1) ^ (1 / 64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_succ_logScale
  filter_upwards [hvtop.eventually_ge_atTop (8 * K * C ^ 9)] with N hlarge
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let LM := logScale (M N + 1)
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hv1 : 1 ≤ v := by dsimp [v]; exact Real.one_le_rpow hQ (by norm_num)
  have hvp : 0 < v := by linarith
  have hLM1 : 1 ≤ LM := logScale_ge_one (M N + 1)
  have hLMp : 0 < LM := by linarith
  have hLM : LM ≤ C * v := hlog N
  have hLMpow : LM ^ 9 ≤ C ^ 9 * v ^ 9 := by
    have h := pow_le_pow_left₀ hLMp.le hLM 9
    simpa only [mul_pow] using h
  have hv22 : 1 ≤ v ^ 22 := one_le_pow₀ hv1
  have hv23 : v ≤ v ^ 23 := by
    have h := mul_le_mul_of_nonneg_left hv22 hvp.le
    calc
      v = v * 1 := by ring
      _ ≤ v * v ^ 22 := h
      _ = v ^ 23 := by rw [pow_succ]; ring
  have hlarge' : 8 * K * C ^ 9 ≤ v ^ 23 := hlarge.trans hv23
  have hsqrt : Real.sqrt Q = v ^ 32 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
    norm_num
  have hmain : 8 * K * LM ^ 9 ≤ Real.sqrt Q := by
    calc
      _ ≤ 8 * K * (C ^ 9 * v ^ 9) :=
        mul_le_mul_of_nonneg_left hLMpow (by positivity)
      _ = (8 * K * C ^ 9) * v ^ 9 := by ring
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

/-- The specific common character cutoff satisfies the comparison. -/
theorem eventually_contourLeft_in_character_strip (D : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ N : ℕ in atTop,
      1 - zetaWidth A (logScale (characterHeightIndex D N + 1)) ≤ contourLeft 1 N :=
  eventually_contourLeft_in_strip_of_log_bound (characterHeightIndex D) (characterLogConstant D)
    (characterLogConstant_ge_one D) (log_characterHeightIndex_le D) A hA

#print axioms character_cutoff_le_index
#print axioms log_characterHeightIndex_le
#print axioms log_characterHeightIndex_pow_le
#print axioms eventually_contourLeft_in_character_strip
end GPY.CharacterContourScale
