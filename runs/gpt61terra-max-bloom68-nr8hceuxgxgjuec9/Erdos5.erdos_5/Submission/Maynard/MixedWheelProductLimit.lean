import Submission.Maynard.EffectiveWheelEmpirical
import Submission.Maynard.FiniteMixedEmpirical
import Submission.Maynard.WheelProductLimit

/-!
# Mixed harmonic/effective logarithmic product limit

For any fixed finite set of coordinates, each independently carrying either
the wheel harmonic weight or the effective prime-slice weight, normalized
logarithmic box sums converge to the same unit-cube integral for every
bounded continuous test.  This includes the heterogeneous `(k+1)`-variable
product needed when squaring a prime-coordinate slice.  It does not yet
remove the product-squarefree restrictions in the actual prime slice.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped BigOperators Topology ENNReal NNReal BoundedContinuousFunction

namespace Maynard.MixedWheelProductLimit

open Maynard.FiniteEmpirical Maynard.FiniteMixedEmpirical Maynard.FiniteProductEmpirical
open Maynard.WheelEmpirical Maynard.EffectiveWheelEmpirical Maynard.WheelLogDistribution
open Maynard.WeakCDF Maynard.WheelProductLimit Maynard.PrimeEffectiveWeight
open Maynard.CoefficientSupport Maynard.CollisionBudget Maynard.SimplexScale Maynard.GrowingWheel
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput GPY.DivisorHarmonic

/-- A coordinate may carry either the effective (`true`) or harmonic
(`false`) scalar weight. -/
noncomputable def mixedWeight {k : ℕ} (kind : Fin k → Bool) (W : ℕ) (i : Fin k) (n : ℕ) : ℝ :=
  if kind i then effectiveWeight W n else harmonicWeight W n

noncomputable def mixedSum {k : ℕ} (kind : Fin k → Bool) (W R : ℕ) (i : Fin k) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, mixedWeight kind W i n

theorem mixedWeight_nonneg {k : ℕ} (kind : Fin k → Bool) (W : ℕ) (i : Fin k) (n : ℕ) :
    0 ≤ mixedWeight kind W i n := by
  unfold mixedWeight
  split_ifs
  · exact effectiveWeight_nonneg W n
  · exact harmonicWeight_nonneg W n

theorem one_le_mixedSum {k W R : ℕ} (hR : 1 ≤ R) (kind : Fin k → Bool) (i : Fin k) :
    1 ≤ mixedSum kind W R i := by
  cases h : kind i
  · simpa [mixedSum, mixedWeight, h, harmonicSum] using one_le_harmonicSum (W := W) hR
  · simpa [mixedSum, mixedWeight, h, effectiveSum] using one_le_effectiveSum (W := W) hR

/-- The probability measure associated with the chosen coordinate weight. -/
noncomputable def mixedEmpirical {k : ℕ} (kind : Fin k → Bool) (W R : ℕ) (i : Fin k) :
    ProbabilityMeasure ℝ :=
  if kind i then effectiveEmpirical W R else wheelEmpirical W R

theorem mixedEmpirical_toMeasure {k : ℕ} (kind : Fin k → Bool) (W R : ℕ) (i : Fin k) :
    (mixedEmpirical kind W R i : Measure ℝ) =
      empiricalMeasure (Finset.Icc 1 (safeLevel R)) (mixedWeight kind W i) (logPoint R) := by
  unfold mixedEmpirical mixedWeight
  cases h : kind i <;>
    simp [h, effectiveEmpirical, wheelEmpirical, empirical]

/-- Heterogeneous independent product sample sum. -/
noncomputable def mixedBoxSum (k R W : ℕ) (kind : Fin k → Bool)
    (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ boxTuples k R, (∏ i : Fin k, mixedWeight kind W i (u i)) * sampledY R F u

/-- The mixed empirical product is the normalized finite mixed sample. -/
theorem mixedEmpirical_pi_integral (k W R : ℕ) (hR : 2 ≤ R)
    (kind : Fin k → Bool) (F : (Fin k → ℝ) → ℝ) :
    (∫ z, F z ∂(ProbabilityMeasure.pi (mixedEmpirical kind W R) : Measure (Fin k → ℝ))) =
      mixedBoxSum k R W kind F / ∏ i : Fin k, mixedSum kind W R i := by
  rw [ProbabilityMeasure.toMeasure_pi]
  simp_rw [mixedEmpirical_toMeasure]
  rw [integral_pi_mixedEmpiricalMeasure k (Finset.Icc 1 (safeLevel R))
    (mixedWeight kind W) (logPoint R) (fun i n hn => mixedWeight_nonneg kind W i n)
    (fun i => by
      change 0 < mixedSum kind W (safeLevel R) i
      linarith [one_le_mixedSum (W := W) (show 1 ≤ safeLevel R by
        have := safeLevel_ge_two R; omega) kind i])]
  rw [safeLevel_eq hR]
  unfold mixedBoxSum mixedSum sampleBox boxTuples sampledY logPoint
  rw [safeLevel_eq hR]

/-- A heterogeneous product of the two empirical families converges
weakly to uniform cube measure. -/
theorem tendsto_mixedEmpirical_pi (k : ℕ) (kind : Fin k → Bool)
    (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => ProbabilityMeasure.pi
      (mixedEmpirical kind (wheel X) (level δ X))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin k => uniform01))) := by
  have hp : Tendsto (fun X : ℕ => mixedEmpirical kind (wheel X) (level δ X))
      atTop (𝓝 (fun _ : Fin k => uniform01)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    unfold mixedEmpirical
    cases hk : kind i
    · simpa [hk] using tendsto_wheelEmpirical δ hδ
    · simpa [hk] using tendsto_effectiveEmpirical δ hδ
  exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hp

/-- Each mixed scalar mass has the same natural density/logarithmic limit. -/
theorem tendsto_mixedSum_density_normalized {k : ℕ} (kind : Fin k → Bool) (i : Fin k)
    (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => mixedSum kind (wheel X) (level δ X) i /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))) atTop (𝓝 1) := by
  have hcut1 (R : ℕ) : powerCutoff 1 R = R := by rw [powerCutoff_eq_floor]; simp
  cases hk : kind i
  · have h := tendsto_wheel_harmonic_powerCutoff δ 1 hδ (by norm_num) le_rfl
    simp_rw [hcut1] at h
    simpa [mixedSum, mixedWeight, hk, harmonicSum] using h
  · have h := tendsto_effectiveSum_powerCutoff δ 1 hδ (by norm_num) le_rfl
    simp_rw [hcut1] at h
    simpa [mixedSum, mixedWeight, hk, effectiveSum] using h

/-- Mixed independent box sums converge to the unit-cube integral on the
natural growing-wheel density/logarithmic scale. -/
theorem tendsto_mixedBox_density_normalized (k : ℕ) (kind : Fin k → Bool)
    (δ : ℝ) (hδ : δ < 1 / 4) (F : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun X : ℕ => mixedBoxSum k (level δ X) (wheel X) kind F /
      ((((wheel X).totient : ℝ) / (wheel X : ℝ)) ^ k * logScale (level δ X) ^ k))
      atTop (𝓝 (∫ z in cube k, F z)) := by
  have hmean := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_mixedEmpirical_pi k kind δ hδ)) F
  rw [uniform01_pi_eq_cube] at hmean
  have hmean' : Tendsto (fun X : ℕ => mixedBoxSum k (level δ X) (wheel X) kind F /
      ∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i) atTop
      (𝓝 (∫ z in cube k, F z)) := by
    apply hmean.congr'
    filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
    exact mixedEmpirical_pi_integral k (wheel X) (level δ X) hX kind F
  have hscalar : Tendsto (fun X : ℕ => ∏ i : Fin k,
      mixedSum kind (wheel X) (level δ X) i /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 1) := by
    have h := tendsto_finsetProd (Finset.univ : Finset (Fin k))
      (fun i hi => tendsto_mixedSum_density_normalized kind i δ hδ)
    simpa using h
  have hlim := hmean'.mul hscalar
  have hlim' : Tendsto (fun X : ℕ =>
      (mixedBoxSum k (level δ X) (wheel X) kind F /
        ∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i) *
      (∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))))
      atTop (𝓝 (∫ z in cube k, F z)) := by simpa using hlim
  apply hlim'.congr'
  filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 1] with X hX
  have hprod : (∏ i : Fin k, mixedSum kind (wheel X) (level δ X) i) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' := one_le_mixedSum (W := wheel X) hX kind i
    linarith
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  field_simp

#print axioms mixedEmpirical_pi_integral
#print axioms tendsto_mixedEmpirical_pi
#print axioms tendsto_mixedSum_density_normalized
#print axioms tendsto_mixedBox_density_normalized

end Maynard.MixedWheelProductLimit
