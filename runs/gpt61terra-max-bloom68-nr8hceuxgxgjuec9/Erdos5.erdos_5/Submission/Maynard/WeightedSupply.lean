import Submission.Maynard.MovingDetector

/-!
# Quantitative weighted supply from the Maynard detector

The already evaluated multidimensional moments imply not merely the existence
of a pair of prime tuple entries: translations containing such a pair carry
at least a fixed positive proportion of the natural sieve-weight scale.  The
result is unconditional for wheel-separated moving admissible tuples.  It
does not yet control small prime factors or outside primes.
-/

open Filter Finset Set Real
open scoped BigOperators Topology BoundedContinuousFunction

namespace Maynard.WeightedSupply

open Maynard.MultiSieve Maynard.CoefficientSupport Maynard.Presieve
open Maynard.PresieveDetector Maynard.PresieveMassLimit Maynard.MovingDetector
open Maynard.BoundedGaps Maynard.GrowingWheel Maynard.SeparatedLocal
open Maynard.SimplexScale Maynard.PiecewiseTest GPY.Bridge GPY.SelbergBridge

/-- The portion of a nonnegative multidimensional sieve mass carried by
translations with at least two prime coordinates. -/
noncomputable def pairWeight {k : ℕ} (A : Finset ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) : ℝ :=
  ∑ n ∈ A.filter (fun n => 1 < (Finset.univ.filter
    (fun i : Fin k => (n + h i).Prime)).card), sieveWeight D coeff h n

theorem pairWeight_nonneg {k : ℕ} (A : Finset ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) : 0 ≤ pairWeight A D coeff h := by
  unfold pairWeight
  exact Finset.sum_nonneg (fun n hn => sieveWeight_nonneg D coeff h n)

/-- A detector excess above one prime is bounded by `(k-1)` times the weight
of translations containing at least two prime coordinates. -/
theorem primeMoment_excess_le_pairWeight {k : ℕ} (A : Finset ℕ)
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) :
    (∑ i : Fin k, primeMoment A D coeff h i) - Maynard.MultiSieve.mass A D coeff h ≤
      ((k : ℝ) - 1) * pairWeight A D coeff h := by
  classical
  rw [sum_primeMoments_eq]
  unfold Maynard.MultiSieve.mass pairWeight
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  let c := (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card
  have hc : c ≤ k := by
    dsimp [c]
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin k)))
      (p := fun i => (n + h i).Prime)
    simpa using h
  have hw : 0 ≤ sieveWeight D coeff h n := sieveWeight_nonneg D coeff h n
  rw [primeCount_eq_card]
  change (c : ℝ) * sieveWeight D coeff h n - sieveWeight D coeff h n ≤
    ((k : ℝ) - 1) * if 1 < c then sieveWeight D coeff h n else 0
  by_cases hpair : 1 < c
  · rw [if_pos hpair]
    have hc' : (c : ℝ) ≤ k := by exact_mod_cast hc
    nlinarith
  · rw [if_neg hpair, mul_zero]
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast (show c ≤ 1 by omega)
    nlinarith

/-- The prime-log detector excess is controlled by the same pair mass. -/
theorem preTheta_excess_le_pairWeight {k X W v : ℕ}
    (D : Finset (Fin k → ℕ)) (coeff : (Fin k → ℕ) → ℝ)
    (h : Fin k → ℕ) (hX : 1 ≤ X) (hshift : ∀ i, h i ≤ X) :
    (∑ i : Fin k, preThetaMoment X W v D coeff h i) -
      Real.log (3 * (X : ℝ)) * preMass X W v D coeff h ≤
      Real.log (3 * (X : ℝ)) * (((k : ℝ) - 1) *
        pairWeight ((Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W]))
          D coeff h) := by
  let A := (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD W])
  have hlog : 0 ≤ Real.log (3 * (X : ℝ)) := by
    apply Real.log_nonneg
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hprime := preThetaMoments_le_log_primeMoments (W := W) (v := v) D coeff h hX hshift
  have hpair := primeMoment_excess_le_pairWeight A D coeff h
  have hmul := mul_le_mul_of_nonneg_left hpair hlog
  change (∑ i : Fin k, preThetaMoment X W v D coeff h i) ≤
    Real.log (3 * (X : ℝ)) * ∑ i : Fin k, primeMoment A D coeff h i at hprime
  change (∑ i : Fin k, preThetaMoment X W v D coeff h i) -
    Real.log (3 * (X : ℝ)) * Maynard.MultiSieve.mass A D coeff h ≤ _
  nlinarith

/-- Fix the already verified smooth test. -/
noncomputable def detectorProfile : (Fin 10000 → ℝ) →ᵇ ℝ :=
  Classical.choose exists_detector_witness

theorem detectorProfile_spec :
    (∀ x, 0 ≤ detectorProfile x ∧ detectorProfile x ≤ 1) ∧
    Function.support detectorProfile ⊆ simplex 10000 ∧
    unitMass 10000 detectorProfile < ((1 / 4 : ℝ) - 1 / 200) *
      ∑ i : Fin 10000, unitSliceJ 9999 detectorProfile i :=
  Classical.choose_spec exists_detector_witness

/-- Positive variational excess of the fixed smooth test. -/
noncomputable def detectorExcess : ℝ :=
  ((1 / 4 : ℝ) - 1 / 200) *
    (∑ i : Fin 10000, unitSliceJ 9999 detectorProfile i) -
      unitMass 10000 detectorProfile

theorem detectorExcess_pos : 0 < detectorExcess := sub_pos.mpr detectorProfile_spec.2.2

/-- A strict fixed fraction of the natural mass scale, available for pairs. -/
noncomputable def pairFraction : ℝ := detectorExcess / 20000

theorem pairFraction_pos : 0 < pairFraction := by
  unfold pairFraction
  exact div_pos detectorExcess_pos (by norm_num)

/-- Explicit pre-sieved bases at scale `X`. -/
noncomputable def activeBases (X v : ℕ) : Finset ℕ :=
  (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v [MOD wheel X])

/-- The pair weight for the fixed profile and fixed sieve level. -/
noncomputable def sampledPairWeight (X v : ℕ) (h : Fin 10000 → ℕ) : ℝ :=
  pairWeight (activeBases X v) (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
    (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) h

/-- For every eventually separated, bounded and admissible moving tuple,
pair translations carry at least `pairFraction` times the natural mass scale
for every sufficiently large `X`.  This is an unconditional weighted lower
bound, not a lower bound on their unweighted cardinality. -/
theorem eventually_sampledPairWeight_lower (h : ℕ → Fin 10000 → ℕ)
    (hsep : ∀ᶠ X : ℕ in atTop, SeparatesDifferences (h X) (wheel X))
    (hshift : ∀ᶠ X : ℕ in atTop, ∀ i, h X i ≤ X)
    (hadm : ∀ᶠ X : ℕ in atTop, Admissible (Finset.univ.image (h X))) :
    ∀ᶠ X : ℕ in atTop,
      pairFraction * massScale (1 / 200 : ℝ) 10000 X <
        sampledPairWeight X (movingResidue h X) (h X) := by
  let v := movingResidue h
  have hred := eventually_movingResidue_reduced h hadm
  have hlim := tendsto_moving_detector_margin 9999 1 (1 / 200 : ℝ)
    (by norm_num) (by norm_num) h v hsep hshift hred detectorProfile
    detectorProfile_spec.1 detectorProfile_spec.2.1
  have hexcess : ∀ᶠ X : ℕ in atTop,
      detectorExcess / 2 <
      ((∑ i : Fin 10000, preThetaMoment X (wheel X) (v X)
        (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
        (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) (h X) i) -
        Real.log (3 * (X : ℝ)) *
          preMass X (wheel X) (v X) (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
            (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile) (h X)) /
      (massScale (1 / 200 : ℝ) 10000 X * Real.log (3 * (X : ℝ))) := by
    have he : detectorExcess / 2 < detectorExcess := by linarith [detectorExcess_pos]
    have he' : detectorExcess / 2 <
        ((1 / 4 : ℝ) - 1 / 200) *
          (∑ i : Fin 10000, unitSliceJ 9999 detectorProfile i) -
          ((1 : ℕ) : ℝ) * unitMass 10000 detectorProfile := by
      simpa only [detectorExcess, Nat.cast_one, one_mul] using he
    have h := hlim.eventually (Ioi_mem_nhds he')
    simpa only [Nat.cast_one, one_mul] using h
  filter_upwards [hexcess, hshift, eventually_ge_atTop 1] with X hex hshiftX hX
  have hlog : 0 < Real.log (3 * (X : ℝ)) := by
    apply Real.log_pos
    have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
    nlinarith
  have hm : 0 < massScale (1 / 200 : ℝ) 10000 X := massScale_pos (by omega)
  have hden : 0 < massScale (1 / 200 : ℝ) 10000 X * Real.log (3 * (X : ℝ)) :=
    mul_pos hm hlog
  have hmargin := (lt_div_iff₀ hden).mp hex
  have hupper := preTheta_excess_le_pairWeight (W := wheel X) (v := v X)
    (validVectors 10000 (level (1 / 200 : ℝ) X) (wheel X))
    (sampledCoefficient (level (1 / 200 : ℝ) X) (wheel X) detectorProfile)
    (h X) hX hshiftX
  have hp0 : 0 ≤ sampledPairWeight X (v X) (h X) := pairWeight_nonneg _ _ _ _
  change _ ≤ Real.log (3 * (X : ℝ)) * (((10000 : ℝ) - 1) *
    sampledPairWeight X (v X) (h X)) at hupper
  have hpair : detectorExcess / 2 * massScale (1 / 200 : ℝ) 10000 X <
      9999 * sampledPairWeight X (v X) (h X) := by
    apply (mul_lt_mul_iff_of_pos_right hlog).mp
    nlinarith
  change detectorExcess / 20000 * massScale (1 / 200 : ℝ) 10000 X <
    sampledPairWeight X (v X) (h X)
  nlinarith

#print axioms primeMoment_excess_le_pairWeight
#print axioms preTheta_excess_le_pairWeight
#print axioms detectorProfile_spec
#print axioms detectorExcess_pos
#print axioms eventually_sampledPairWeight_lower

end Maynard.WeightedSupply
