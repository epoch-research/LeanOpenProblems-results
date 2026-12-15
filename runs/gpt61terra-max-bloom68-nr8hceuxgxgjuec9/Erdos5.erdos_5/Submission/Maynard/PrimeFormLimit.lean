import Submission.Maynard.PrimeSliceIntegral
import Submission.Maynard.RelativeErrors

/-!
# Unconditional Maynard prime-form asymptotic

The sampled prime diagonal and the exact separated prime quadratic form
both converge to the standard squared coordinate-slice integral.  This
combines the evaluated principal slice with the previously proved summed
off-slice and cross-coordinate collision bounds.  It is a fixed-tuple
arithmetic ingredient, not yet the actual prime-log moment.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.PrimeFormLimit

open Maynard.CoefficientSupport Maynard.PrimeSliceDiagonal Maynard.RelativeErrors
open Maynard.PrimeSliceIntegral Maynard.SeparatedForms Maynard.SimplexScale
open Maynard.PiecewiseTest Maynard.GrowingWheel
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- Positivity of the natural prime diagonal normalization. -/
theorem primeDiagonalScale_pos (k R X : ℕ) :
    0 < (((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (k + 1) * logScale R ^ (k + 1) := by
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hL : 0 < logScale R := by have := logScale_ge_one R; linarith
  positivity

/-- The full ideal prime diagonal has the standard squared-slice limit. -/
theorem tendsto_sampledPrimeDiagonal (m : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ => sampledPrimeDiagonal (level δ X) (wheel X) F i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 (unitSliceJ m F i)) := by
  have hprincipal := tendsto_principalPrimeDiagonal m δ hδ i F hF hsupp
  have habs := tendsto_sampled_yDiagonal_sub_principal_relative (level δ)
    ((tendsto_level_atTop δ hδ).eventually_ge_atTop 1) F hF i
  have hdiff : Tendsto (fun X : ℕ =>
      (sampledPrimeDiagonal (level δ X) (wheel X) F i -
        principalPrimeDiagonal (level δ X) (wheel X)
          (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [] with X
    have hden := primeDiagonalScale_pos (m + 1) (level δ X) X
    simp only [Function.comp_def, abs_div, abs_of_pos hden]
  have hlim := hdiff.add hprincipal
  have hlim' : Tendsto (fun X : ℕ =>
      (sampledPrimeDiagonal (level δ X) (wheel X) F i -
        principalPrimeDiagonal (level δ X) (wheel X)
          (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)) +
      principalPrimeDiagonal (level δ X) (wheel X)
        (validVectors (m + 1) (level δ X) (wheel X)) (sampledY (level δ X) F) i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)))
      atTop (𝓝 (unitSliceJ m F i)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

/-- The actual separated prime quadratic form, with all cross-coordinate
coprimality restrictions, has the standard squared-slice limit. -/
theorem tendsto_sampledPrimeForm (m : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (i : Fin (m + 1)) (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1)) :
    Tendsto (fun X : ℕ =>
      primeForm (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 (unitSliceJ m F i)) := by
  have hdiag := tendsto_sampledPrimeDiagonal m δ hδ i F hF hsupp
  have habs := tendsto_sampled_prime_collision_relative (level δ)
    ((tendsto_level_atTop δ hδ).eventually_ge_atTop 1) F hF i
  have hdiff : Tendsto (fun X : ℕ =>
      (primeForm (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) i -
          sampledPrimeDiagonal (level δ X) (wheel X) F i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) *
        logScale (level δ X) ^ (m + 2))) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [] with X
    have hden := primeDiagonalScale_pos (m + 1) (level δ X) X
    simp only [Function.comp_def, abs_div, abs_of_pos hden]
  have hlim := hdiff.add hdiag
  have hlim' : Tendsto (fun X : ℕ =>
      (primeForm (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) i -
          sampledPrimeDiagonal (level δ X) (wheel X) F i) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)) +
      sampledPrimeDiagonal (level δ X) (wheel X) F i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ (m + 2) * logScale (level δ X) ^ (m + 2)))
      atTop (𝓝 (unitSliceJ m F i)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms tendsto_sampledPrimeDiagonal
#print axioms tendsto_sampledPrimeForm

end Maynard.PrimeFormLimit
