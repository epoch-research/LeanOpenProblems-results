import Submission.Maynard.WheelHarmonicRelative
import Submission.GPY.LocalUniformInput

/-!
# Logarithmic distribution of the scalar wheel weights

For each fixed `t ∈ [0,1]`, the squarefree reciprocal-totient weight up to
`⌊R^t⌋₊`, normalized by `(φ(W)/W)(1+log R)`, tends to `t` along the
explicit growing wheel and any fixed-power level `R`.  Thus the scalar
logarithmic coordinate has the uniform cumulative distribution.  The
multidimensional product and prime-slice limits require further work.
-/

open Filter Finset Real
open scoped BigOperators Topology

namespace Maynard.WheelLogDistribution

open Maynard.GrowingWheel Maynard.CollisionBudget Maynard.WheelHarmonicRelative
open GPY.Bridge GPY.ScaleBounds GPY.MomentComponents GPY.LocalUniformInput

/-- The natural cutoff `⌊R^t⌋₊`, expressed using the existing floored level. -/
noncomputable def powerCutoff (t : ℝ) (R : ℕ) : ℕ := level ((1 / 4 : ℝ) - t) R

theorem powerCutoff_eq_floor (t : ℝ) (R : ℕ) :
    powerCutoff t R = ⌊(R : ℝ) ^ t⌋₊ := by
  unfold powerCutoff level
  congr 2
  ring

theorem powerCutoff_zero (R : ℕ) : powerCutoff 0 R = 1 := by
  rw [powerCutoff_eq_floor]
  simp

/-- For exponents at most one, the cutoff does not exceed a positive base. -/
theorem powerCutoff_le_self {t : ℝ} (ht : t ≤ 1) {R : ℕ} (hR : 1 ≤ R) :
    powerCutoff t R ≤ R := by
  rw [powerCutoff_eq_floor]
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hp : (R : ℝ) ^ t ≤ (R : ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR1 ht
  have hfl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg R) t)
  exact_mod_cast hfl.trans hp

/-- The true and always-positive logarithmic scales are asymptotically equal. -/
theorem tendsto_log_level_div_logScale (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => Real.log (level δ X : ℝ) / logScale (level δ X))
      atTop (𝓝 1) := by
  have htop : Tendsto (fun X : ℕ => logScale (level δ X)) atTop atTop := by
    have h := Filter.tendsto_atTop_add_const_right atTop 1 (tendsto_log_level_atTop δ hδ)
    simpa only [logScale, add_comm] using h
  have hinv : Tendsto (fun X : ℕ => (logScale (level δ X))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp htop
  have hlim : Tendsto (fun X : ℕ => 1 - (logScale (level δ X))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  apply hlim.congr'
  filter_upwards [] with X
  have hL : logScale (level δ X) ≠ 0 := by
    have := logScale_ge_one (level δ X)
    linarith
  dsimp [logScale] at *
  field_simp
  <;> ring

/-- The logarithm of `⌊R^t⌋₊` divided by the level scale tends to `t` for
positive `t`. -/
theorem tendsto_powerCutoff_log_ratio (δ t : ℝ) (hδ : δ < 1 / 4) (ht : 0 < t) :
    Tendsto (fun X : ℕ =>
      Real.log (powerCutoff t (level δ X) : ℝ) / logScale (level δ X))
      atTop (𝓝 t) := by
  have ht' : (1 / 4 : ℝ) - t < 1 / 4 := by linarith
  have hpow := (tendsto_level_log_ratio ((1 / 4 : ℝ) - t) ht').comp
    (tendsto_level_atTop δ hδ)
  have hscale := tendsto_log_level_div_logScale δ hδ
  have hlim := hpow.mul hscale
  have hlim' : Tendsto (fun X : ℕ =>
      (Real.log (powerCutoff t (level δ X) : ℝ) / Real.log (level δ X : ℝ)) *
      (Real.log (level δ X : ℝ) / logScale (level δ X))) atTop (𝓝 t) := by
    simpa only [Function.comp_def, powerCutoff, sub_sub_cancel, mul_one] using hlim
  apply hlim'.congr'
  filter_upwards [(tendsto_log_level_atTop δ hδ).eventually_ge_atTop 1] with X hX
  have hlog : Real.log (level δ X : ℝ) ≠ 0 := by linarith
  field_simp

/-- The scalar wheel weights have the uniform logarithmic cumulative
limit on `[0,1]`. -/
theorem tendsto_wheel_harmonic_powerCutoff (δ t : ℝ) (hδ : δ < 1 / 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun X : ℕ =>
      harmonicSum (wheel X) (powerCutoff t (level δ X)) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 t) := by
  let N : ℕ → ℕ := fun X => powerCutoff t (level δ X)
  have hN : ∀ᶠ X : ℕ in atTop, N X ≤ level δ X := by
    filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 1] with X hX
    exact powerCutoff_le_self ht1 hX
  have herr := tendsto_wheel_harmonic_relative_error δ hδ N hN
  have hratio : Tendsto (fun X : ℕ => Real.log (N X : ℝ) / logScale (level δ X))
      atTop (𝓝 t) := by
    rcases eq_or_lt_of_le ht0 with rfl | ht
    · simp only [N, powerCutoff_zero, Nat.cast_one, Real.log_one, zero_div]
      exact tendsto_const_nhds
    · exact tendsto_powerCutoff_log_ratio δ t hδ ht
  have hlim := herr.add hratio
  have hlim' : Tendsto (fun X : ℕ =>
      (harmonicSum (wheel X) (N X) -
        (((wheel X).totient : ℝ) / (wheel X : ℝ)) * Real.log (N X : ℝ)) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)) +
      Real.log (N X : ℝ) / logScale (level δ X)) atTop (𝓝 t) := by
    simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
  field_simp
  <;> ring

#print axioms powerCutoff_le_self
#print axioms tendsto_log_level_div_logScale
#print axioms tendsto_powerCutoff_log_ratio
#print axioms tendsto_wheel_harmonic_powerCutoff

end Maynard.WheelLogDistribution
