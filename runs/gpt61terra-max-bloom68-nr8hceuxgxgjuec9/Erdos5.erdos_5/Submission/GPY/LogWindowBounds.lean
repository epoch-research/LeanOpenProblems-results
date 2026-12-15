import Submission.GPY.UniformEulerVariation
import Submission.GPY.LocalUniformInput

/-!
# Elementary bounds for logarithmic tuple windows

The GPY detector uses windows of order `log X`, while its sieve level is a
fixed positive power of `X`.  This file collects elementary logarithmic and
floor estimates needed to specialize uniform Euler-product bounds to those
windows.  It does not use prime distribution.
-/

open Complex Real Finset Filter
open scoped Topology BigOperators
set_option maxHeartbeats 5000000
namespace GPY.LogWindowBounds
open GPY.ScaleBounds GPY.Bridge GPY.MomentComponents

/-- The always-positive logarithmic scale is monotone on the naturals. -/
theorem logScale_mono {m n : ℕ} (hmn : m ≤ n) : logScale m ≤ logScale n := by
  by_cases hm : m = 0
  · subst m
    simp only [logScale, Nat.cast_zero, Real.log_zero, add_zero]
    exact logScale_ge_one n
  · have hm1 : 1 ≤ m := by omega
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have h := Real.log_le_log hmR hmnR
    dsimp [logScale]
    linarith

/-- Any fixed power of `1+log L` is negligible compared with `L`. -/
theorem tendsto_log_one_add_pow_div (m : ℕ) :
    Tendsto (fun L : ℝ => (1 + Real.log L) ^ m / L) atTop (𝓝 0) := by
  have hsmall : Tendsto (fun L : ℝ => Real.log L ^ m / L) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (m : ℝ) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    simpa only [Real.rpow_natCast, Real.rpow_one] using h
  have hlim : Tendsto (fun L : ℝ => (2 : ℝ) ^ m * (Real.log L ^ m / L)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hsmall.const_mul ((2 : ℝ) ^ m)
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    exact div_nonneg (pow_nonneg (by have := Real.log_nonneg hL; linarith) _) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with L hL hlog
    have hb : 1 + Real.log L ≤ 2 * Real.log L := by linarith
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log L) hb m
    have hd : (1 + Real.log L) ^ m / L ≤ (2 * Real.log L) ^ m / L :=
      div_le_div_of_nonneg_right hp (by linarith)
    simpa only [mul_pow, mul_div_assoc] using hd

/-- A convenient natural cutoff comparable to `L`, and larger than every
window of size at most `A L`. -/
noncomputable def cutoff (A L : ℝ) : ℕ := ⌈(A + 1) * L⌉₊ + 2

theorem cutoff_properties (A L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) :
    2 ≤ cutoff A L ∧ L ≤ (cutoff A L : ℝ) ∧ A * L ≤ (cutoff A L : ℝ) ∧
      (cutoff A L : ℝ) ≤ (A + 4) * L := by
  have hx : 0 ≤ (A + 1) * L := mul_nonneg (by linarith) (by linarith)
  have hlo := Nat.le_ceil ((A + 1) * L)
  have hhi := Nat.ceil_lt_add_one hx
  have hcast : (cutoff A L : ℝ) = (⌈(A + 1) * L⌉₊ : ℝ) + 2 := by simp [cutoff]
  rw [hcast]
  constructor
  · dsimp [cutoff]
    omega
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- For `H ≤ A L`, both `logScale H` and the logarithm of the cutoff are
bounded by a constant times `1+log L`, uniformly in `H`. -/
theorem log_window_le (A L : ℝ) (hA : 0 ≤ A) (hL : 1 ≤ L) (H : ℕ)
    (hH : (H : ℝ) ≤ A * L) :
    logScale H ≤ (1 + Real.log (A + 4)) * (1 + Real.log L) ∧
      Real.log (cutoff A L : ℝ) ≤
        Real.log (A + 4) + Real.log L := by
  obtain ⟨hT2, hLT, hAT, hTupper⟩ := cutoff_properties A L hA hL
  have hHT : H ≤ cutoff A L := by exact_mod_cast hH.trans hAT
  have hT0 : (0 : ℝ) < cutoff A L := by exact_mod_cast (show 0 < cutoff A L by omega)
  have hA4 : 1 ≤ A + 4 := by linarith
  have hA40 : (A + 4) ≠ 0 := by linarith
  have hL0 : L ≠ 0 := by linarith
  have hlogA : 0 ≤ Real.log (A + 4) := Real.log_nonneg hA4
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlogT := Real.log_le_log hT0 hTupper
  rw [Real.log_mul hA40 hL0] at hlogT
  constructor
  · have hmono := logScale_mono hHT
    have hterm : 1 + Real.log (cutoff A L : ℝ) ≤
        (1 + Real.log (A + 4)) * (1 + Real.log L) := by nlinarith [mul_nonneg hlogA hlogL]
    exact hmono.trans hterm
  · exact hlogT

/-- The floored GPY window is eventually bounded by a constant times the
logarithm of its floored sieve level. -/
theorem eventually_window_le_log_level (eta δ : ℝ) (heta : 0 < eta) (hδ : δ < 1 / 4) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℕ in atTop,
      (window eta X : ℝ) ≤ A * Real.log (level δ X : ℝ) := by
  let α : ℝ := (1 / 4 : ℝ) - δ
  have hα : 0 < α := by dsimp [α]; linarith
  refine ⟨2 * eta / α, by positivity, ?_⟩
  have hratio := tendsto_level_log_ratio δ hδ
  have hratio' : ∀ᶠ X : ℕ in atTop,
      α / 2 < Real.log (level δ X : ℝ) / Real.log (X : ℝ) :=
    hratio.eventually (Ioi_mem_nhds (show α / 2 < α by linarith))
  filter_upwards [eventually_ge_atTop 2, hratio'] with X hX hRX
  have hlogX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hfloor : (window eta X : ℝ) ≤ eta * Real.log (X : ℝ) :=
    Nat.floor_le (mul_nonneg heta.le (Real.log_natCast_nonneg X))
  have hratio'' := (lt_div_iff₀ hlogX).mp hRX
  have hmul := mul_le_mul_of_nonneg_left hratio''.le (show 0 ≤ 2 * eta / α by positivity)
  have heq : (2 * eta / α) * (α / 2 * Real.log (X : ℝ)) = eta * Real.log (X : ℝ) := by
    field_simp
  rw [heq] at hmul
  exact hfloor.trans hmul

#print axioms logScale_mono
#print axioms tendsto_log_one_add_pow_div
#print axioms cutoff_properties
#print axioms log_window_le
#print axioms eventually_window_le_log_level
end GPY.LogWindowBounds
