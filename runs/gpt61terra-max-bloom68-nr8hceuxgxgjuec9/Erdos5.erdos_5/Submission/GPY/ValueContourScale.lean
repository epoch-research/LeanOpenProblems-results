import Submission.GPY.CharacterValueZeroFree
import Submission.GPY.CharacterContourScale

/-!
# Fitting a value-dependent zero-free strip to the Perron contour

If `‖L(1,χ)‖` has a lower bound of size `c / log(N)^(1/8)`, then the
explicit value-dependent strip proved earlier contains the slow Perron
rectangle.  This is a scale comparison only: no such uniform lower bound is
asserted in this file.
-/

open Complex Real Set Filter Finset
open scoped Topology
set_option maxHeartbeats 15000000
namespace GPY.ValueContourScale
open GPY.CharacterValueZeroFree GPY.RealCharacterStripConstants GPY.CharacterContourScale
open GPY.ZetaZeroFreeConstants GPY.ContourScale GPY.ScaleBounds

/-- A capped positive constant times the inverse eighth power of the main
logarithmic scale. -/
noncomputable def contourValue (c : ℝ) (N : ℕ) : ℝ :=
  min c 1 / logScale (N + 1) ^ (1 / 8 : ℝ)

theorem contourValue_pos (c : ℝ) (hc : 0 < c) (N : ℕ) :
    0 < contourValue c N := by
  dsimp [contourValue]
  have h := logScale_ge_one (N + 1)
  positivity

theorem contourValue_le_one (c : ℝ) (hc : 0 < c) (N : ℕ) :
    contourValue c N ≤ 1 := by
  let Q := logScale (N + 1)
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hpow : 1 ≤ Q ^ (1 / 8 : ℝ) := Real.one_le_rpow hQ (by norm_num)
  have hmin : min c 1 ≤ 1 := min_le_right _ _
  dsimp [contourValue]
  apply (div_le_one (by positivity : 0 < Q ^ (1 / 8 : ℝ))).2
  linarith

theorem contourValue_le_uncapped (c : ℝ) (N : ℕ) :
    contourValue c N ≤ c / logScale (N + 1) ^ (1 / 8 : ℝ) := by
  dsimp [contourValue]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by have := logScale_ge_one (N + 1); linarith) _)

/-- The value-dependent strip contains both vertical edges of the slow
rectangle eventually, for every fixed logarithmic modulus exponent. -/
theorem eventually_value_strip_contains_contour (D : ℕ) (A c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop,
      1 - valueStripWidth A (logScale (characterHeightIndex D N + 1)) (contourValue c N) ≤
        contourLeft 1 N ∧
      contourRight N ≤
        1 + valueStripWidth A (logScale (characterHeightIndex D N + 1)) (contourValue c N) := by
  let C := characterLogConstant D
  let K := valueStripConstant A
  let c₁ := min c 1
  have hC : 1 ≤ C := characterLogConstant_ge_one D
  have hCp : 0 < C := by linarith
  have hK : 0 < K := by
    dsimp [K, valueStripConstant]
    have := zetaK_pos A hA
    have := zetaD_pos
    positivity
  have hc₁ : 0 < c₁ := lt_min hc (by norm_num)
  have hvtop : Tendsto (fun N : ℕ => logScale (N + 1) ^ (1 / 64 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 64)).comp tendsto_succ_logScale
  filter_upwards [hvtop.eventually_ge_atTop (4 * K * C ^ 12 / c₁)] with N hlarge
  let Q := logScale (N + 1)
  let v := Q ^ (1 / 64 : ℝ)
  let L := logScale (characterHeightIndex D N + 1)
  let lval := contourValue c N
  let d := valueStripWidth A L lval
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hv1 : 1 ≤ v := by dsimp [v]; exact Real.one_le_rpow hQ (by norm_num)
  have hvp : 0 < v := by linarith
  have hL : 1 ≤ L := logScale_ge_one (characterHeightIndex D N + 1)
  have hLp : 0 < L := by linarith
  have hlval : 0 < lval := contourValue_pos c hc N
  have hlval1 : lval ≤ 1 := contourValue_le_one c hc N
  have hd : 0 < d := valueStripWidth_pos A L lval hA hL hlval
  have hv8 : v ^ 8 = Q ^ (1 / 8 : ℝ) := by
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
    norm_num
  have hlvaleq : lval = c₁ / v ^ 8 := by
    dsimp [lval, contourValue, c₁, Q]
    rw [hv8]
  have hLbound : L ≤ C * v := log_characterHeightIndex_le D N
  have hLpow : L ^ 12 ≤ C ^ 12 * v ^ 12 := by
    have h := pow_le_pow_left₀ hLp.le hLbound 12
    simpa only [mul_pow] using h
  have hinv := valueStripWidth_inv_le A L lval hA hL hlval hlval1
  have hinv' : d⁻¹ ≤ (K * C ^ 12 / c₁) * v ^ 20 := by
    calc
      _ ≤ K * L ^ 12 / lval := hinv
      _ ≤ K * (C ^ 12 * v ^ 12) / lval :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hK.le) hlval.le
      _ = (K * C ^ 12 / c₁) * v ^ 20 := by
        rw [hlvaleq]
        have hv8ne : v ^ 8 ≠ 0 := by positivity
        field_simp
        <;> ring_nf
  have hv11 : 1 ≤ v ^ 11 := one_le_pow₀ hv1
  have hv12 : v ≤ v ^ 12 := by
    have h := mul_le_mul_of_nonneg_left hv11 hvp.le
    calc
      v = v * 1 := by ring
      _ ≤ v * v ^ 11 := h
      _ = v ^ 12 := by rw [pow_succ]; ring
  have hlarge' : 4 * K * C ^ 12 / c₁ ≤ v ^ 12 := hlarge.trans hv12
  have hsqrt : Real.sqrt Q = v ^ 32 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [v]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
    norm_num
  have hmain : 4 * d⁻¹ ≤ Real.sqrt Q := by
    calc
      _ ≤ 4 * ((K * C ^ 12 / c₁) * v ^ 20) :=
        mul_le_mul_of_nonneg_left hinv' (by norm_num)
      _ = (4 * K * C ^ 12 / c₁) * v ^ 20 := by ring
      _ ≤ v ^ 12 * v ^ 20 := mul_le_mul_of_nonneg_right hlarge' (by positivity)
      _ = v ^ 32 := by rw [← pow_add]
      _ = Real.sqrt Q := hsqrt.symm
  have hsqrtp : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQp
  have hwidth : 4 / Real.sqrt Q ≤ d := by
    apply (div_le_iff₀ hsqrtp).2
    have h := mul_le_mul_of_nonneg_right hmain hd.le
    have hcancel : d⁻¹ * d = 1 := inv_mul_cancel₀ hd.ne'
    nlinarith
  have hsqrtn : 0 ≤ Real.sqrt Q := Real.sqrt_nonneg Q
  have hsqrtsq := Real.sq_sqrt hQp.le
  have hsqrtle : Real.sqrt Q ≤ Q := by nlinarith
  have hinvQ : Q⁻¹ ≤ (Real.sqrt Q)⁻¹ := (inv_le_inv₀ hQp hsqrtp).2 hsqrtle
  have hr : Q⁻¹ ≤ d := by
    have h := mul_nonneg (show 0 ≤ (3 : ℝ) by norm_num) (inv_nonneg.mpr hsqrtp.le)
    rw [div_eq_mul_inv] at hwidth
    linarith
  constructor
  · change 1 - d ≤ 1 - 4 * 1 / Real.sqrt Q
    linarith
  · change 1 + Q⁻¹ ≤ 1 + d
    linarith

/-- A coarse integral-power bound for the logarithmic derivative on that
rectangle. -/
theorem value_contour_logderiv_bound (D N : ℕ) (A c : ℝ)
    (hA : 0 ≤ A) (hc : 0 < c) :
    zetaD * valueStripConstant A * logScale (characterHeightIndex D N + 1) ^ 12 /
      contourValue c N ≤
      (zetaD * valueStripConstant A * characterLogConstant D ^ 12 / min c 1) *
        logScale (N + 1) ^ 13 := by
  let Q := logScale (N + 1)
  let L := logScale (characterHeightIndex D N + 1)
  let C := characterLogConstant D
  let K := zetaD * valueStripConstant A
  let c₁ := min c 1
  have hQ : 1 ≤ Q := logScale_ge_one (N + 1)
  have hQp : 0 < Q := by linarith
  have hL : 1 ≤ L := logScale_ge_one (characterHeightIndex D N + 1)
  have hC : 1 ≤ C := characterLogConstant_ge_one D
  have hK : 0 ≤ K := by
    dsimp [K, valueStripConstant]
    have := zetaK_pos A hA
    have := zetaD_pos
    positivity
  have hc₁ : 0 < c₁ := lt_min hc (by norm_num)
  have hvQ : Q ^ (1 / 64 : ℝ) ≤ Q := by
    calc
      _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      _ = Q := Real.rpow_one Q
  have hLbound : L ≤ C * Q :=
    (log_characterHeightIndex_le D N).trans (mul_le_mul_of_nonneg_left hvQ (by linarith))
  have hLpow : L ^ 12 ≤ C ^ 12 * Q ^ 12 := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ L) hLbound 12
    simpa only [mul_pow] using h
  have hpQ : Q ^ (1 / 8 : ℝ) ≤ Q := by
    calc
      _ ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      _ = Q := Real.rpow_one Q
  have hp0 : 0 ≤ Q ^ (1 / 8 : ℝ) := Real.rpow_nonneg hQp.le _
  change K * L ^ 12 / (c₁ / Q ^ (1 / 8 : ℝ)) ≤ (K * C ^ 12 / c₁) * Q ^ 13
  calc
    _ = (K * L ^ 12 / c₁) * Q ^ (1 / 8 : ℝ) := by field_simp
    _ ≤ (K * (C ^ 12 * Q ^ 12) / c₁) * Q := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLpow hK) hc₁.le
      · exact hpQ
      · exact hp0
      · positivity
    _ = _ := by ring

#print axioms contourValue_pos
#print axioms contourValue_le_one
#print axioms contourValue_le_uncapped
#print axioms eventually_value_strip_contains_contour
#print axioms value_contour_logderiv_bound
end GPY.ValueContourScale
