import Submission.GPY.MomentComponents

/-!
# Elementary bounds for the GPY scale

These are floor, logarithm and real-power estimates used to show that the
combinatorial remainder terms are negligible.  They contain no information
about the distribution of primes.
-/

open Filter Real
open scoped Topology

namespace GPY.ScaleBounds

open GPY.Bridge GPY.MomentComponents

/-- A convenient always-positive logarithmic scale. -/
noncomputable def logScale (X : ℕ) : ℝ := 1 + Real.log (X : ℝ)

theorem logScale_ge_one (X : ℕ) : 1 ≤ logScale X := by
  dsimp [logScale]
  have := Real.log_natCast_nonneg X
  linarith

/-- The floored GPY level has square at most `√X` when `δ ≥ 0`. -/
theorem level_sq_le_sqrt (δ : ℝ) (hδ : 0 ≤ δ) (X : ℕ) (hX : 1 ≤ X) :
    ((level δ X : ℝ) ^ 2) ≤ Real.sqrt (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hfl : (level δ X : ℝ) ≤ (X : ℝ) ^ ((1 / 4 : ℝ) - δ) := by
    exact Nat.floor_le (Real.rpow_nonneg hX0 _)
  have hpower : (X : ℝ) ^ ((1 / 4 : ℝ) - δ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (level δ X)) (hfl.trans hpower) 2
  have heq : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt (X : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0, Real.sqrt_eq_rpow]
    norm_num
  simpa only [heq] using hsq

/-- In particular, the squared level is at most `X`. -/
theorem level_sq_le_X (δ : ℝ) (hδ : 0 ≤ δ) (X : ℕ) (hX : 1 ≤ X) :
    level δ X ^ 2 ≤ X := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hroot : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · exact hX0
    · nlinarith
  have h := (level_sq_le_sqrt δ hδ X hX).trans hroot
  exact_mod_cast h

/-- The logarithm of the floored level still tends to infinity. -/
theorem tendsto_log_level_atTop (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => Real.log (level δ X : ℝ)) atTop atTop := by
  have hα : 0 < (1 / 4 : ℝ) - δ := by linarith
  have hpow : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 / 4 : ℝ) - δ)) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hlevel : Tendsto (fun X : ℕ => level δ X) atTop atTop := by
    simpa only [level, Function.comp_def] using
      (tendsto_nat_floor_atTop (α := ℝ)).comp hpow
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hlevel)

/-- Every fixed power of `1+log X` is negligible compared with `√X`. -/
theorem tendsto_logScale_pow_div_sqrt (m : ℕ) :
    Tendsto (fun X : ℕ => logScale X ^ m / Real.sqrt (X : ℝ)) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ m / Real.sqrt (X : ℝ))
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast, Real.sqrt_eq_rpow] using
      h.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun X : ℕ => (2 : ℝ) ^ m *
      (Real.log (X : ℝ) ^ m / Real.sqrt (X : ℝ))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul ((2 : ℝ) ^ m)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [] with X
    exact div_nonneg (pow_nonneg (le_trans (by norm_num) (logScale_ge_one X)) _)
      (Real.sqrt_nonneg _)
  · have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlog.eventually_ge_atTop 1] with X hX
    have hb : logScale X ≤ 2 * Real.log (X : ℝ) := by dsimp [logScale]; linarith
    have hp := pow_le_pow_left₀ (le_trans (by norm_num) (logScale_ge_one X)) hb m
    have hd := div_le_div_of_nonneg_right hp (Real.sqrt_nonneg (X : ℝ))
    simpa only [mul_pow, mul_div_assoc] using hd

/-- Constant multiplying the unweighted GPY main scale. -/
noncomputable def massConstant (k ell : ℕ) : ℝ :=
  (((Nat.choose (2 * ell) ell : ℝ) / ((k + 2 * ell).factorial : ℝ)) /
    (k.factorial : ℝ))

theorem massConstant_pos (k ell : ℕ) : 0 < massConstant k ell := by
  have hc : 0 < (Nat.choose (2 * ell) ell : ℝ) := by
    exact_mod_cast (Nat.choose_pos (n := 2 * ell) (k := ell) (by omega))
  have hf₁ : 0 < ((k + 2 * ell).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hf₂ : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  dsimp [massConstant]
  positivity

theorem baseScale_eq (X H R k ell : ℕ) :
    baseScale X H R k ell = massConstant k ell * (X : ℝ) * (H : ℝ) ^ k *
      Real.log (R : ℝ) ^ (k + 2 * ell) := rfl

#print axioms level_sq_le_sqrt
#print axioms level_sq_le_X
#print axioms tendsto_log_level_atTop
#print axioms tendsto_logScale_pow_div_sqrt
#print axioms massConstant_pos

end GPY.ScaleBounds
