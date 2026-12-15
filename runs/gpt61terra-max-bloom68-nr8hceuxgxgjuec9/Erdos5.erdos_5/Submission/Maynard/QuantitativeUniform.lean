import Submission.Maynard.QuantitativeCount
import Submission.Maynard.GeneralUniform

/-!
# Uniform quantitative short-tuple supply

The family-by-family quantitative count has the same positive constant and
logarithmic exponent for every admissible short wheel-separated moving tuple.
A diagonal-choice argument therefore makes the bound uniform over all such
tuples at each sufficiently large scale.  The separation and short-window
conditions remain explicit.
-/

open Filter Finset Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.QuantitativeUniform

open Maynard.GrowingWheel Maynard.SeparatedLocal Maynard.WeightedPintz
open Maynard.OutsideMainBound Maynard.SimplexScale Maynard.PiecewiseTest
open Maynard.QuantitativeRemoval Maynard.QuantitativeSupply Maynard.QuantitativeCount
open Maynard.GeneralUniform Maynard.UniformConsecutive Maynard.BoundedGaps
open GPY.ScaleBounds GPY.SelbergBridge

/-- A uniform lower count for all admissible injective short separated tuples
at every sufficiently large scale. -/
theorem eventually_uniform_short_count_of_score {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F) :
    ∀ᶠ X : ℕ in atTop, ∀ a : Fin (m + 1) → ℕ,
      SeparatesDifferences a (wheel X) → Function.Injective a →
      Admissible (Finset.univ.image a) →
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ) →
      (cleanFraction δ F η ^ 2 / (3 * ((m + 1 : ℕ) : ℝ))) *
          (X : ℝ) / logScale (3 * X) ^ countExponent (m + 1) ≤
        ((consecutiveBases (Finset.Ioc X (2 * X)) a).card : ℝ) := by
  let P : ℕ → (Fin (m + 1) → ℕ) → Prop := fun X a =>
    SeparatesDifferences a (wheel X) ∧ Function.Injective a ∧
      Admissible (Finset.univ.image a) ∧
      (tupleWidth a : ℝ) ≤ η * Real.log (X : ℝ)
  let Q : ℕ → (Fin (m + 1) → ℕ) → Prop := fun X a =>
    (cleanFraction δ F η ^ 2 / (3 * ((m + 1 : ℕ) : ℝ))) *
        (X : ℝ) / logScale (3 * X) ^ countExponent (m + 1) ≤
      ((consecutiveBases (Finset.Ioc X (2 * X)) a).card : ℝ)
  have hd : ∀ᶠ X : ℕ in atTop, P X (factorialTuple (m + 1)) :=
    eventually_factorial_fallback η hη
  have hmoving (f : ℕ → Fin (m + 1) → ℕ) (hf : ∀ᶠ X : ℕ in atTop, P X (f X)) :
      ∀ᶠ X : ℕ in atTop, Q X (f X) := by
    have hs := hf.mono (fun X hX => hX.1)
    have hi := hf.mono (fun X hX => hX.2.1)
    have ha := hf.mono (fun X hX => hX.2.2.1)
    have hw := hf.mono (fun X hX => hX.2.2.2)
    exact eventually_consecutive_count_of_score δ hδ0 hδ F hF hsupp hscore η hη hmargin
      f hs hi ha hw
  have huniform := eventually_forall_of_moving_families P Q
    (fun _ => factorialTuple (m + 1)) hd hmoving
  filter_upwards [huniform] with X hX a hs hi ha hw
  exact hX a ⟨hs, hi, ha, hw⟩

#print axioms eventually_uniform_short_count_of_score

end Maynard.QuantitativeUniform
