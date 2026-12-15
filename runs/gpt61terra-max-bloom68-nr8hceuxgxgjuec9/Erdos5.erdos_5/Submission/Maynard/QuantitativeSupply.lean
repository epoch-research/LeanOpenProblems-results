import Submission.Maynard.GeneralConsecutive
import Submission.Maynard.QuantitativeRemoval

/-!
# Positive retained weight for consecutive tuple entries

The positive Maynard pair supply exceeds the total outside-prime weight by a
fixed positive multiple of the natural mass scale, under the same verified
short-window and wheel-separation hypotheses.  Quantitative finite deletion
places this whole difference on translations containing globally consecutive
prime tuple entries.
-/

open Filter Finset Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.QuantitativeSupply

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.MovingDetector Maynard.WeightedSupply Maynard.WeightedPintz
open Maynard.WeightedRemoval Maynard.OutsiderReduction Maynard.OutsideMainBound
open Maynard.PresieveMassLimit Maynard.SimplexScale Maynard.PiecewiseTest
open Maynard.GeneralConsecutive Maynard.QuantitativeRemoval
open GPY.Bridge GPY.ScaleBounds GPY.SelbergBridge

/-- Half of the strict pair-supply minus outside-prime budget. -/
noncomputable def cleanFraction {m : ℕ} (δ : ℝ)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) (η : ℝ) : ℝ :=
  (Maynard.GeneralWeightedSupply.pairFraction δ F -
    outsideMainConstant (m + 1) * η) / 2

theorem cleanFraction_pos {m : ℕ} {δ η : ℝ}
    {F : (Fin (m + 1) → ℝ) →ᵇ ℝ}
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F) :
    0 < cleanFraction δ F η := by
  unfold cleanFraction
  linarith

/-- The retained consecutive-entry translations carry a fixed positive
fraction of the natural mass scale at every sufficiently large scale. -/
theorem eventually_consecutiveWeight_lower_of_score {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (η : ℝ) (hη : 0 < η)
    (hmargin : outsideMainConstant (m + 1) * η <
      Maynard.GeneralWeightedSupply.pairFraction δ F)
    (h : ℕ → Fin (m + 1) → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hinj : ∀ᶠ X : ℕ in atTop, Function.Injective (h X))
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X)))
    (hwidth : ∀ᶠ X : ℕ in atTop,
      (tupleWidth (h X) : ℝ) ≤ η * Real.log (X : ℝ)) :
    ∀ᶠ X : ℕ in atTop,
      cleanFraction δ F η * massScale δ (m + 1) X <
        ∑ n ∈ consecutiveBases (activeBases X (movingResidue h X)) (h X),
          sieveWeight (validVectors (m + 1) (level δ X) (wheel X))
            (sampledCoefficient (level δ X) (wheel X) F) (h X) n := by
  let B := outsideMainConstant (m + 1)
  let P := Maynard.GeneralWeightedSupply.pairFraction δ F
  let ε := cleanFraction δ F η
  have hε : 0 < ε := cleanFraction_pos hmargin
  have heq : P - (B * η + ε) = ε := by
    dsimp [P, B, ε, cleanFraction]
    ring
  have ⟨hwidthX, hwidthScale⟩ := eventually_short_width_bounds h η hη hwidth
  have hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X := by
    filter_upwards [hwidthX] with X hw i
    exact (tuple_le_width (h X) i).trans hw
  have hpair := Maynard.GeneralWeightedSupply.eventually_sampledPairWeight_lower
    δ hδ0 hδ F hF hsupp hscore h hsep hshift hadm
  have herr := Maynard.GeneralOutsider.eventually_sampled_outside_error_small
    δ hδ0 hδ F hF h (movingResidue h) (η + 1) ε
    (by linarith) hε hwidthScale hwidthX
  have hmain := eventually_sum_outsiderMain_le (k := m + 1) δ η hδ hη F hF
  filter_upwards [hpair, herr, hmain, hsep, hinj, hwidth,
    eventually_ge_atTop 2] with X hp he hm hs hi hw hX
  let v := movingResidue h X
  let S := massScale δ (m + 1) X
  let T := Real.log (X : ℝ)
  let M := Maynard.GeneralOutsider.sampledOutsideMain δ F X v (h X)
  let Θ := Maynard.GeneralOutsider.sampledOutsideTheta δ F X v (h X)
  let Q := Maynard.GeneralWeightedSupply.sampledPairWeight δ F X v (h X)
  let O := Maynard.GeneralOutsider.sampledOutsideWeight δ F X v (h X)
  have hS : 0 < S := massScale_pos (by omega)
  have hT : 0 < T := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hM : M ≤ B * η * S * T := hm v (h X) hs hw
  have hE : |Θ - M| < ε * S * T := he
  have hΘ : Θ < (B * η + ε) * S * T := by
    have hh := (abs_lt.mp hE).2
    nlinarith
  have hOT : O * T ≤ Θ := by
    simpa only [mul_comm] using
      Maynard.GeneralOutsider.sampledOutsideWeight_mul_log_le_theta δ F (h X) hX
  have hO : O < (B * η + ε) * S :=
    (mul_lt_mul_iff_of_pos_right hT).mp (hOT.trans_lt hΘ)
  have hQ : P * S < Q := hp
  let D := validVectors (m + 1) (level δ X) (wheel X)
  let coeff := sampledCoefficient (level δ X) (wheel X) F
  have hret := consecutive_weight_ge_pair_sub_outside (activeBases X v)
    (tupleWidth (h X)) D coeff (h X) hi (tuple_le_width (h X))
  have hmargin' : ε * S < Q - O := by
    rw [← heq]
    nlinarith
  change ε * S < ∑ n ∈ consecutiveBases (activeBases X v) (h X),
    sieveWeight D coeff (h X) n
  exact hmargin'.trans_le hret

#print axioms cleanFraction_pos
#print axioms eventually_consecutiveWeight_lower_of_score

end Maynard.QuantitativeSupply
