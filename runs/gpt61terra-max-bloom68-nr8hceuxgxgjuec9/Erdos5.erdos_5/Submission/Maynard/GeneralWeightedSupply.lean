import Submission.Maynard.WeightedSupply

/-!
# Weighted Maynard pair supply for an arbitrary detector

The earlier Pintz application fixed a 10,000-dimensional profile.  This
module isolates the same quantitative pair supply for any positive
finite dimension and any verified bounded-continuous test with a strict
Maynard detector margin.  It makes no assumption about consecutive primes.
-/

open Filter Finset Set Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.GeneralWeightedSupply

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.Presieve
open Maynard.PresieveDetector Maynard.PresieveMassLimit Maynard.MovingDetector
open Maynard.WeightedSupply Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.SimplexScale Maynard.PiecewiseTest GPY.Bridge GPY.SelbergBridge

/-- The strict limiting detector excess for a given profile. -/
noncomputable def detectorExcess {m : ℕ} (δ : ℝ)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) : ℝ :=
  ((1 / 4 : ℝ) - δ) * (∑ i : Fin (m + 1), unitSliceJ m F i) -
    unitMass (m + 1) F

/-- A fixed positive fraction of the natural mass scale carried by pair
translations, whenever the detector excess is positive. -/
noncomputable def pairFraction {m : ℕ} (δ : ℝ)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ) : ℝ :=
  detectorExcess δ F / (2 * (((m + 1 : ℕ) : ℝ)))

theorem detectorExcess_pos {m : ℕ} {δ : ℝ}
    {F : (Fin (m + 1) → ℝ) →ᵇ ℝ}
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i) :
    0 < detectorExcess δ F := sub_pos.mpr hscore

theorem pairFraction_pos {m : ℕ} {δ : ℝ}
    {F : (Fin (m + 1) → ℝ) →ᵇ ℝ}
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i) :
    0 < pairFraction δ F := by
  unfold pairFraction
  exact div_pos (detectorExcess_pos hscore) (by positivity)

/-- Pair weight for an arbitrary fixed detector profile. -/
noncomputable def sampledPairWeight {m : ℕ} (δ : ℝ)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (X v : ℕ) (h : Fin (m + 1) → ℕ) : ℝ :=
  pairWeight (activeBases X v) (validVectors (m + 1) (level δ X) (wheel X))
    (sampledCoefficient (level δ X) (wheel X) F) h

/-- Positive weighted pair supply for every admissible, separated moving
tuple to which the verified multidimensional moment theorem applies. -/
theorem eventually_sampledPairWeight_lower {m : ℕ} (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (F : (Fin (m + 1) → ℝ) →ᵇ ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hsupp : Function.support F ⊆ simplex (m + 1))
    (hscore : unitMass (m + 1) F < ((1 / 4 : ℝ) - δ) *
      ∑ i : Fin (m + 1), unitSliceJ m F i)
    (h : ℕ → Fin (m + 1) → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X))) :
    ∀ᶠ X : ℕ in atTop,
      pairFraction δ F * massScale δ (m + 1) X <
        sampledPairWeight δ F X (movingResidue h X) (h X) := by
  let v := movingResidue h
  let E := detectorExcess δ F
  let K : ℝ := (m + 1 : ℕ)
  have hE : 0 < E := detectorExcess_pos hscore
  have hK : 0 < K := by dsimp [K]; positivity
  have hred := eventually_movingResidue_reduced h hadm
  have hlim := tendsto_moving_detector_margin m 1 δ hδ0 hδ h v hsep hshift hred F hF hsupp
  have hexcess : ∀ᶠ X : ℕ in atTop,
      E / 2 <
      ((∑ i : Fin (m + 1), preThetaMoment X (wheel X) (v X)
        (validVectors (m + 1) (level δ X) (wheel X))
        (sampledCoefficient (level δ X) (wheel X) F) (h X) i) -
        Real.log (3 * (X : ℝ)) *
          preMass X (wheel X) (v X) (validVectors (m + 1) (level δ X) (wheel X))
            (sampledCoefficient (level δ X) (wheel X) F) (h X)) /
      (massScale δ (m + 1) X * Real.log (3 * (X : ℝ))) := by
    have he : E / 2 < E := by linarith
    have he' : E / 2 < ((1 / 4 : ℝ) - δ) *
        (∑ i : Fin (m + 1), unitSliceJ m F i) -
          ((1 : ℕ) : ℝ) * unitMass (m + 1) F := by
      simpa only [E, detectorExcess, Nat.cast_one, one_mul] using he
    have hh := hlim.eventually (Ioi_mem_nhds he')
    simpa only [Nat.cast_one, one_mul] using hh
  filter_upwards [hexcess, hshift, eventually_ge_atTop 1] with X hex hshiftX hX
  let S := massScale δ (m + 1) X
  let P := sampledPairWeight δ F X (v X) (h X)
  have hlog : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hS : 0 < S := massScale_pos (by omega)
  have hden : 0 < S * Real.log (3 * (X : ℝ)) := mul_pos hS hlog
  have hmargin := (lt_div_iff₀ hden).mp hex
  have hupper := preTheta_excess_le_pairWeight (W := wheel X) (v := v X)
    (validVectors (m + 1) (level δ X) (wheel X))
    (sampledCoefficient (level δ X) (wheel X) F) (h X) hX hshiftX
  have hP : 0 ≤ P := pairWeight_nonneg _ _ _ _
  change _ ≤ Real.log (3 * (X : ℝ)) * ((K - 1) * P) at hupper
  have hpair : E / 2 * S < (K - 1) * P := by
    apply (mul_lt_mul_iff_of_pos_right hlog).mp
    nlinarith
  have hbound : (K - 1) * P ≤ P * K := by nlinarith
  have hdiv : (E / 2 * S) / K < P := (div_lt_iff₀ hK).2 (hpair.trans_le hbound)
  change E / (2 * K) * S < P
  convert hdiv using 1 <;> ring

#print axioms detectorExcess_pos
#print axioms pairFraction_pos
#print axioms eventually_sampledPairWeight_lower

end Maynard.GeneralWeightedSupply
