import Submission.Maynard.GrowingWheel
import Submission.GPY.BVImpliesPNT
import Submission.GPY.UnconditionalDistribution
import Submission.Maynard.PresieveBV

/-!
# A power saving in the growing primorial wheel

The existing wheel satisfies a substantially stronger bound than the
coarse `W ≤ 1 + log X`: using the independently verified PNT, its size is
at most `(1 + log X)^(9/10)` eventually.  This leaves room for arbitrary
fixed powers of the double logarithm in residue-count boundary errors.
-/

open Filter Real
open scoped Topology

namespace Maynard.WheelSlack

open Maynard.GrowingWheel GPY.ScaleBounds

/-- The Chebyshev function has its usual asymptotic along natural
arguments, unconditionally. -/
theorem tendsto_theta_nat :
    Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
  GPY.BVImpliesPNT.tendsto_chebyshev_theta_nat_of_GPYMaxBV
    GPY.UnconditionalDistribution.gpyMaxBV

/-- The slowly growing primorial has a fixed power saving relative to the
logarithmic scale. -/
theorem eventually_wheel_le_logScale_rpow :
    ∀ᶠ X : ℕ in atTop, (wheel X : ℝ) ≤ (logScale X) ^ (9 / 10 : ℝ) := by
  have htheta := tendsto_theta_nat.comp tendsto_wheelDepth
  have hθ := htheta.eventually (Iio_mem_nhds (show (1 : ℝ) < 6 / 5 by norm_num))
  filter_upwards [hθ, tendsto_wheelDepth.eventually_ge_atTop 1] with X hθX hDX
  let D := wheelDepth X
  let L := logScale X
  have hD : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hL : 0 < L := by dsimp [L]; have := logScale_ge_one X; linarith
  have hfloor : 0 < ⌊L⌋₊ := Nat.floor_pos.mpr (by dsimp [L]; exact logScale_ge_one X)
  have hpow : (4 : ℝ) ^ D ≤ L := by
    have hn : 4 ^ D ≤ ⌊L⌋₊ := Nat.pow_log_le_self 4 hfloor.ne'
    have hr : (4 : ℝ) ^ D ≤ (⌊L⌋₊ : ℝ) := by exact_mod_cast hn
    exact hr.trans (Nat.floor_le hL.le)
  have hlog : (D : ℝ) * Real.log 4 ≤ Real.log L := by
    have h := Real.log_le_log (show 0 < (4 : ℝ) ^ D by positivity) hpow
    simpa only [Real.log_pow, mul_comm] using h
  have hθbound : Chebyshev.theta (D : ℝ) < (6 / 5 : ℝ) * D := by
    have hh : Chebyshev.theta (D : ℝ) / (D : ℝ) < 6 / 5 := hθX
    exact (div_lt_iff₀ hD).mp hh
  have hcoeff : (6 / 5 : ℝ) ≤ (9 / 10 : ℝ) * Real.log 4 := by
    rw [Real.log_four_eq]
    have := Real.log_two_gt_d9
    linarith
  have hθle : Chebyshev.theta (D : ℝ) ≤ (9 / 10 : ℝ) * Real.log L := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hD.le
    have hmul' := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 9 / 10 by norm_num)
    nlinarith
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  apply (Real.le_rpow_iff_log_le hW hL).mpr
  have hthetaeq : Chebyshev.theta (D : ℝ) = Real.log (wheel X : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    rfl
  linarith


/-- Every fixed power of `1 + log x` is negligible compared with any
positive real power of a real variable tending to infinity. -/
theorem tendsto_real_log_one_pow_div_rpow (A : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (1 + Real.log x) ^ A / x ^ ε) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun x : ℝ => Real.log x ^ A / x ^ ε) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (A : ℝ) hε).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast] using h
  have hlim : Tendsto (fun x : ℝ => (2 : ℝ) ^ A *
      (Real.log x ^ A / x ^ ε)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul ((2 : ℝ) ^ A)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (pow_nonneg (by linarith [Real.log_nonneg hx]) _)
      (Real.rpow_nonneg (by linarith) ε)
  · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hb : 1 + Real.log x ≤ 2 * Real.log x := by linarith
    have hp := pow_le_pow_left₀ (by linarith [Real.log_nonneg hx1] : 0 ≤ 1 + Real.log x) hb A
    have hd := div_le_div_of_nonneg_right hp (Real.rpow_nonneg (by linarith : 0 ≤ x) ε)
    simpa only [mul_pow, mul_div_assoc] using hd

/-- Wheel size times any fixed double-logarithmic power is negligible
relative to the logarithmic ambient scale. -/
theorem tendsto_wheel_loglog_pow_div_logScale (A : ℕ) :
    Tendsto (fun X : ℕ => (wheel X : ℝ) * (1 + Real.log (logScale X)) ^ A /
      logScale X) atTop (𝓝 0) := by
  have hsmall := (tendsto_real_log_one_pow_div_rpow A (ε := (1 / 10 : ℝ))
    (by norm_num)).comp tendsto_logScale
  apply squeeze_zero' ?_ ?_ hsmall
  · filter_upwards [] with X
    have hL : 1 ≤ logScale X := logScale_ge_one X
    have hl : 0 ≤ 1 + Real.log (logScale X) := by linarith [Real.log_nonneg hL]
    positivity
  · filter_upwards [eventually_wheel_le_logScale_rpow] with X hW
    let L := logScale X
    have hL : 1 ≤ L := logScale_ge_one X
    have hLp : 0 < L := by linarith
    have hf : 0 ≤ (1 + Real.log L) ^ A := by
      exact pow_nonneg (by linarith [Real.log_nonneg hL]) _
    have hb := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW hf) hLp.le
    have heq : L ^ (9 / 10 : ℝ) * (1 + Real.log L) ^ A / L =
        (1 + Real.log L) ^ A / L ^ (1 / 10 : ℝ) := by
      have hpow : L = L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hLp]
        norm_num
      have ha : L ^ (9 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hLp _).ne'
      calc
        _ = L ^ (9 / 10 : ℝ) * (1 + Real.log L) ^ A /
            (L ^ (9 / 10 : ℝ) * L ^ (1 / 10 : ℝ)) := by rw [← hpow]
        _ = _ := by field_simp
    change (wheel X : ℝ) * (1 + Real.log L) ^ A / L ≤
      L ^ (9 / 10 : ℝ) * (1 + Real.log L) ^ A / L at hb
    rw [heq] at hb
    simpa only [Function.comp_def] using hb

/-- If `H` is at most a constant times `L`, its logarithmic scale is at
most a constant times `1 + log L`.  This holds also at `H=0`. -/
theorem logScale_le_loglog_of_le (C L : ℝ) (hC : 0 ≤ C) (hL : 1 ≤ L)
    (H : ℕ) (hH : (H : ℝ) ≤ C * L) :
    logScale H ≤ (1 + Real.log (C + 1)) * (1 + Real.log L) := by
  have hCp : 1 ≤ C + 1 := by linarith
  have hlC : 0 ≤ Real.log (C + 1) := Real.log_nonneg hCp
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  by_cases hzero : H = 0
  · subst H
    simp only [logScale, Nat.cast_zero, Real.log_zero, add_zero]
    nlinarith [mul_nonneg hlC hlL]
  · have hHp : (0 : ℝ) < H := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have hCL : (H : ℝ) ≤ (C + 1) * L := by nlinarith
    have hlog := Real.log_le_log hHp hCL
    rw [Real.log_mul (by linarith : C + 1 ≠ 0) (by linarith : L ≠ 0)] at hlog
    dsimp [logScale]
    nlinarith [mul_nonneg hlC hlL]

/-- Uniform boundary saving for any interval length bounded by a fixed
multiple of the logarithmic scale. -/
theorem eventually_wheel_interval_boundary_small (A : ℕ) (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (H : ℝ) ≤ C * logScale X →
      (wheel X : ℝ) * logScale H ^ A / logScale X < ε := by
  let K : ℝ := 1 + Real.log (C + 1)
  have hK : 0 ≤ K := by dsimp [K]; linarith [Real.log_nonneg (show 1 ≤ C + 1 by linarith)]
  have hlim : Tendsto (fun X : ℕ => K ^ A * ((wheel X : ℝ) *
      (1 + Real.log (logScale X)) ^ A / logScale X)) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_loglog_pow_div_logScale A).const_mul (K ^ A)
  have hsmall := hlim.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with X hs H hH
  let L := logScale X
  have hLp : 0 < L := by have := logScale_ge_one X; linarith
  have hB := logScale_le_loglog_of_le C L hC (logScale_ge_one X) H hH
  have hp := pow_le_pow_left₀ (by have := logScale_ge_one H; linarith : 0 ≤ logScale H) hB A
  have hb := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (wheel X))) hLp.le
  have heq : (wheel X : ℝ) * (K * (1 + Real.log L)) ^ A / L =
      K ^ A * ((wheel X : ℝ) * (1 + Real.log L) ^ A / L) := by rw [mul_pow]; ring
  have hb' : (wheel X : ℝ) * logScale H ^ A / L ≤
      K ^ A * ((wheel X : ℝ) * (1 + Real.log L) ^ A / L) := by
    change (wheel X : ℝ) * logScale H ^ A / L ≤
      (wheel X : ℝ) * (K * (1 + Real.log L)) ^ A / L at hb
    simpa only [heq] using hb
  exact hb'.trans_lt hs

#print axioms tendsto_real_log_one_pow_div_rpow
#print axioms tendsto_wheel_loglog_pow_div_logScale
#print axioms logScale_le_loglog_of_le
#print axioms eventually_wheel_interval_boundary_small

#print axioms tendsto_theta_nat
#print axioms eventually_wheel_le_logScale_rpow

end Maynard.WheelSlack
