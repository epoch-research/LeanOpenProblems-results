import Submission.Maynard.SquarefreeHarmonicEstimate
import Submission.GPY.LogWindowBounds

/-!
# One-dimensional logarithmic distribution for the growing wheel

The explicit wheel grows slowly enough that its `O(log W)` harmonic
boundary error is negligible even after division by its density `φ(W)/W`.
Combining this with the squarefree large-prime tails gives a uniform scalar
relative asymptotic for any cutoff `N(X) ≤ level δ X`.  This is a verified
one-dimensional distribution statement; the multidimensional simplex
Riemann sums and the prime `g`-weighted slice remain separate inputs.
-/

open Filter Finset Real
open scoped BigOperators Topology ArithmeticFunction.omega

namespace Maynard.WheelHarmonicLimit

open Maynard.GrowingWheel Maynard.WheelRatio Maynard.CollisionBudget
open Maynard.SquarefreeHarmonicEstimate Maynard.TotientWeights
open GPY.Bridge GPY.MomentComponents GPY.ScaleBounds GPY.TotientHarmonic
open GPY.LogWindowBounds GPY.DivisorSquareTail

/-- The wheel-density-normalized `O(log W)` boundary error is negligible
compared with the logarithm of any fixed-power sieve level. -/
theorem tendsto_wheel_boundary_over_level (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ =>
      ((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        (5 + Real.log (wheel X : ℝ)) / logScale (level δ X)) atTop (𝓝 0) := by
  let α : ℝ := (1 / 4 : ℝ) - δ
  have hα : 0 < α := by dsimp [α]; linarith
  let c : ℝ := α / 4
  have hc : 0 < c := by dsimp [c]; positivity
  have hL : Tendsto logScale atTop atTop := tendsto_logScale
  have hsmall : Tendsto (fun X : ℕ => (1 + Real.log (logScale X)) ^ 3 / logScale X)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_log_one_add_pow_div 3).comp hL
  have hupper : Tendsto (fun X : ℕ => (5 / c) *
      ((1 + Real.log (logScale X)) ^ 3 / logScale X)) atTop (𝓝 0) := by
    simpa using hsmall.const_mul (5 / c)
  have hratio := tendsto_level_log_ratio δ hδ
  have hevent : ∀ᶠ X : ℕ in atTop,
      α / 2 < Real.log (level δ X : ℝ) / Real.log (X : ℝ) :=
    hratio.eventually (Ioi_mem_nhds (show α / 2 < α by linarith))
  have hlogX : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply squeeze_zero' ?_ ?_ hupper
  · filter_upwards [] with X
    have hlogW := Real.log_natCast_nonneg (wheel X)
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by
      have := logScale_ge_one (level δ X); linarith)
  · filter_upwards [hevent, hlogX.eventually_ge_atTop 1] with X hrat hlogX1
    let L : ℝ := logScale X
    let M : ℝ := 1 + Real.log L
    let LR : ℝ := logScale (level δ X)
    let W : ℕ := wheel X
    have hL1 : 1 ≤ L := logScale_ge_one X
    have hLp : 0 < L := by linarith
    have hMp : 0 ≤ M := by
      dsimp [M]
      have h := Real.log_nonneg hL1
      linarith
    have hWpos : 0 < W := (wheel_properties X).1
    have hWr : (0 : ℝ) < W := by exact_mod_cast hWpos
    have hWle : (W : ℝ) ≤ L := (wheel_properties X).2.2
    have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_natCast_nonneg W
    have hscaleW : logScale W ≤ M := by
      dsimp [logScale, M]
      linarith [Real.log_le_log hWr hWle]
    have hscaleW0 : 0 ≤ logScale W := by have := logScale_ge_one W; linarith
    have hρ0 : 0 ≤ (W : ℝ) / (W.totient : ℝ) := by positivity
    have hρ : (W : ℝ) / (W.totient : ℝ) ≤ logScale W ^ 2 := by
      simpa [logScale] using totient_ratio_le_log_sq W hWpos
    have hboundary : 0 ≤ 5 + Real.log (W : ℝ) := by linarith
    have hboundary' : 5 + Real.log (W : ℝ) ≤ 5 * logScale W := by
      dsimp [logScale]
      linarith
    have hnum : ((W : ℝ) / (W.totient : ℝ)) * (5 + Real.log (W : ℝ)) ≤ 5 * M ^ 3 := by
      calc
        _ ≤ logScale W ^ 2 * (5 * logScale W) :=
          mul_le_mul hρ hboundary' hboundary (by positivity)
        _ = 5 * logScale W ^ 3 := by ring
        _ ≤ 5 * M ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscaleW0 hscaleW 3) (by norm_num)
    have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
    have hlogR := (lt_div_iff₀ hlogXpos).mp hrat
    have hLR : c * L ≤ LR := by
      dsimp [c, L, LR, logScale]
      nlinarith [mul_nonneg hα.le (show 0 ≤ Real.log (X : ℝ) - 1 by linarith)]
    have hden : 0 < c * L := mul_pos hc hLp
    have hnum0 : 0 ≤ ((W : ℝ) / (W.totient : ℝ)) * (5 + Real.log (W : ℝ)) :=
      mul_nonneg hρ0 hboundary
    have hupper0 : 0 ≤ 5 * M ^ 3 := by positivity
    have hdiv := div_le_div₀ hupper0 hnum hden hLR
    change ((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
      (5 + Real.log (wheel X : ℝ)) / logScale (level δ X) ≤ _ at hdiv
    calc
      _ ≤ (5 * M ^ 3) / (c * L) := hdiv
      _ = (5 / c) * ((1 + Real.log (logScale X)) ^ 3 / logScale X) := by
        dsimp [M, L]
        ring

#print axioms tendsto_wheel_boundary_over_level

end Maynard.WheelHarmonicLimit
