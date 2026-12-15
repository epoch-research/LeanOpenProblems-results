import Submission.Maynard.MassDiagonalEvaluation
import Submission.Maynard.MassCollisionEstimate

/-!
# Unconditional Maynard mass-form asymptotic

The true separated multidimensional mass quadratic form, with the actual
sampled inverse coefficients and explicit growing wheel, has the expected
unit-simplex mass limit.  This combines the evaluated mass diagonal with
the independently verified cross-coordinate collision estimate.  The
prime form is not evaluated here, so this theorem alone does not prove
bounded prime gaps.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.MassFormLimit

open Maynard.CoefficientSupport Maynard.SeparatedForms Maynard.RelativeErrors
open Maynard.MassDiagonalEvaluation Maynard.SimplexScale Maynard.PiecewiseTest
open Maynard.GrowingWheel GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- The actual separated mass form converges to the unit-cube mass of every
bounded continuous simplex-supported test. -/
theorem tendsto_sampledMassForm (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (F : (Fin k → ℝ) →ᵇ ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex k) :
    Tendsto (fun X : ℕ =>
      massForm (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (unitMass k F)) := by
  have hFabs : ∀ x, |F x| ≤ 1 := fun x => by rw [abs_of_nonneg (hF x).1]; exact (hF x).2
  have hdiag := tendsto_sampledMassDiagonal k δ hδ F hFabs hsupp
  have habs := tendsto_sampled_mass_collision_relative (level δ)
    ((tendsto_level_atTop δ hδ).eventually_ge_atTop 1) F hF
  have hdiff : Tendsto (fun X : ℕ =>
      (massForm (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) -
          sampledMassDiagonal (level δ X) (wheel X) F) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply habs.congr'
    filter_upwards [] with X
    have hden : 0 < (((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k *
        logScale (level δ X) ^ k := by
      have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
      have hφ : (0 : ℝ) < (wheel X).totient := by
        exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
      have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
      positivity
    simp only [Function.comp_def, abs_div, abs_of_pos hden]
  have hlim := hdiff.add hdiag
  have hlim' : Tendsto (fun X : ℕ =>
      (massForm (validVectors k (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) -
          sampledMassDiagonal (level δ X) (wheel X) F) /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k) +
      sampledMassDiagonal (level δ X) (wheel X) F /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (unitMass k F)) := by simpa only [zero_add] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  ring

#print axioms tendsto_sampledMassForm

end Maynard.MassFormLimit
