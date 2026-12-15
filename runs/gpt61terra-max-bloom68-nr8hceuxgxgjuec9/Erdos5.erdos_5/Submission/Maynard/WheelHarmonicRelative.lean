import Submission.Maynard.WheelHarmonicLimit

/-!
# Relative scalar distribution for the growing wheel

The explicit squarefree reciprocal-totient estimate holds uniformly over
all cutoffs not exceeding the fixed-power sieve level.  After normalization
by the wheel density and the logarithmic level, its error tends to zero.
This is a one-dimensional result; it does not evaluate a multidimensional
sieve diagonal or prove a prime-gap theorem.
-/

open Filter Finset Real
open scoped BigOperators Topology ArithmeticFunction.omega

namespace Maynard.WheelHarmonicRelative

open Maynard.GrowingWheel Maynard.WheelRatio Maynard.CollisionBudget
open Maynard.WheelHarmonicLimit Maynard.SquarefreeHarmonicEstimate
open GPY.Bridge GPY.ScaleBounds GPY.LogWindowBounds GPY.DivisorSquareTail

/-- Uniform relative scalar error for any moving cutoff at most the level. -/
theorem tendsto_wheel_harmonic_relative_error
    (δ : ℝ) (hδ : δ < 1 / 4) (N : ℕ → ℕ)
    (hN : ∀ᶠ X : ℕ in atTop, N X ≤ level δ X) :
    Tendsto (fun X : ℕ =>
      (harmonicSum (wheel X) (N X) -
        (((wheel X).totient : ℝ) / (wheel X : ℝ)) * Real.log (N X : ℝ)) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 0) := by
  let C : ℝ := Real.sqrt (∑' n : ℕ, squareWeight 4 n)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hr : Tendsto (fun X : ℕ =>
      ((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        Real.sqrt (1 / (wheelDepth X : ℝ))) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_wheel_ratio_pow_mul_sqrt_inv 1
  have hup : Tendsto (fun X : ℕ =>
      ((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        (5 + Real.log (wheel X : ℝ)) / logScale (level δ X) +
      (1 + C) * (((wheel X : ℝ) / ((wheel X).totient : ℝ)) *
        Real.sqrt (1 / (wheelDepth X : ℝ)))) atTop (𝓝 0) := by
    simpa using (tendsto_wheel_boundary_over_level δ hδ).add (hr.const_mul (1 + C))
  apply (tendsto_zero_iff_abs_tendsto_zero _).2
  apply squeeze_zero' ?_ ?_ hup
  · filter_upwards [] with X
    exact abs_nonneg _
  · filter_upwards [hN, tendsto_wheelDepth.eventually_ge_atTop 1] with X hNX hDX
    let W := wheel X
    let D := wheelDepth X
    let L := logScale (level δ X)
    let a : ℝ := 1 / (D : ℝ)
    let s : ℝ := Real.sqrt a
    let ρ : ℝ := (W.totient : ℝ) / (W : ℝ)
    let v : ℝ := (W : ℝ) / (W.totient : ℝ)
    have hW : 0 < W := (wheel_properties X).1
    have hWr : (0 : ℝ) < W := by exact_mod_cast hW
    have hφ : (0 : ℝ) < W.totient := by exact_mod_cast (Nat.totient_pos.mpr hW)
    have hρ : 0 < ρ := div_pos hφ hWr
    have hv : 0 ≤ v := le_of_lt (div_pos hWr hφ)
    have hL : 0 < L := by dsimp [L]; have := logScale_ge_one (level δ X); linarith
    have hD : (1 : ℝ) ≤ D := by exact_mod_cast hDX
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by dsimp [a]; exact (div_le_one (by linarith)).2 hD
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have has : a ≤ s := by
      dsimp [s]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    have hcoef : 0 ≤ a + C * s := by positivity
    have hsmall : a + C * s ≤ (1 + C) * s := by nlinarith
    have hbound := harmonicSum_sub_density_log_le (N := N X) hW hDX
      (primorial_contains_small_primes D)
    change |harmonicSum W (N X) - ρ * Real.log (N X : ℝ)| ≤
      5 + Real.log (W : ℝ) + logScale (N X) * (a + C * s) at hbound
    have hLmono : logScale (N X) ≤ L := logScale_mono hNX
    have hmul := mul_le_mul_of_nonneg_right hLmono hcoef
    have hnum : |harmonicSum W (N X) - ρ * Real.log (N X : ℝ)| ≤
        5 + Real.log (W : ℝ) + L * (a + C * s) := by linarith
    have hden : 0 < ρ * L := mul_pos hρ hL
    have hdiv := div_le_div_of_nonneg_right hnum hden.le
    have heq : (5 + Real.log (W : ℝ) + L * (a + C * s)) / (ρ * L) =
        v * (5 + Real.log (W : ℝ)) / L + v * (a + C * s) := by
      dsimp [ρ, v]
      field_simp
      <;> ring
    have hvsmall := mul_le_mul_of_nonneg_left hsmall hv
    rw [heq] at hdiv
    have hlast : v * (a + C * s) ≤ (1 + C) * (v * s) := by nlinarith
    change |(harmonicSum W (N X) - ρ * Real.log (N X : ℝ)) / (ρ * L)| ≤
      v * (5 + Real.log (W : ℝ)) / L + (1 + C) * (v * s)
    rw [abs_div, abs_of_pos hden]
    linarith

#print axioms tendsto_wheel_harmonic_relative_error

end Maynard.WheelHarmonicRelative
