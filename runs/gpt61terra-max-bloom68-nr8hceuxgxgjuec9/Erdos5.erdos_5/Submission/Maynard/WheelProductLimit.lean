import Submission.Maynard.WeakCDF
import Submission.Maynard.FiniteProductEmpirical
import Submission.Maynard.CoefficientSupport

/-!
# Independent-coordinate logarithmic product limit

For every fixed dimension, finite products of the normalized scalar wheel
probability measures converge weakly to Lebesgue measure on the unit cube.
Equivalently, every bounded continuous function has the expected limit when
sampled at independent logarithmic divisor coordinates.  The arithmetic
restriction that the product of divisor coordinates be squarefree has not
yet been imposed in this module.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Maynard.WheelProductLimit

open Maynard.FiniteEmpirical Maynard.FiniteProductEmpirical Maynard.WheelEmpirical
open Maynard.WeakCDF Maynard.WheelLogDistribution Maynard.GrowingWheel
open Maynard.CollisionBudget Maynard.SimplexScale Maynard.CoefficientSupport
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput GPY.DivisorHarmonic

/-- Product of unit-interval probability measures is restricted cube
Lebesgue measure. -/
theorem uniform01_pi_eq_cube (k : ℕ) :
    (ProbabilityMeasure.pi (fun _ : Fin k => uniform01) : Measure (Fin k → ℝ)) =
      (volume : Measure (Fin k → ℝ)).restrict (cube k) := by
  rw [ProbabilityMeasure.toMeasure_pi]
  change Measure.pi (fun _ : Fin k => (volume : Measure ℝ).restrict (Set.Icc 0 1)) = _
  rw [← Measure.restrict_pi_pi, ← volume_pi]
  rfl

/-- Finite products of the wheel empirical measures converge weakly to
uniform cube measure. -/
theorem tendsto_wheelEmpirical_pi (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => ProbabilityMeasure.pi
      (fun _ : Fin k => wheelEmpirical (wheel X) (level δ X))) atTop
      (𝓝 (ProbabilityMeasure.pi (fun _ : Fin k => uniform01))) := by
  have hp : Tendsto (fun X : ℕ => (fun _ : Fin k => wheelEmpirical (wheel X) (level δ X)))
      atTop (𝓝 (fun _ : Fin k => uniform01)) :=
    tendsto_pi_nhds.mpr (fun i => tendsto_wheelEmpirical δ hδ)
  exact (ProbabilityMeasure.continuous_pi.tendsto _).comp hp

/-- An independent-coordinate weighted sample sum. -/
noncomputable def independentBoxSum (k R W : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ u ∈ boxTuples k R, (∏ i : Fin k, harmonicWeight W (u i)) * sampledY R F u

/-- The empirical product integral is the independent weighted box sum
divided by the full scalar weight to the `k`th power. -/
theorem wheelEmpirical_pi_integral (k W R : ℕ) (hR : 2 ≤ R)
    (F : (Fin k → ℝ) → ℝ) :
    (∫ z, F z ∂(ProbabilityMeasure.pi (fun _ : Fin k => wheelEmpirical W R) :
      Measure (Fin k → ℝ))) = independentBoxSum k R W F / harmonicSum W R ^ k := by
  rw [ProbabilityMeasure.toMeasure_pi]
  change (∫ z, F z ∂Measure.pi (fun _ : Fin k =>
      empiricalMeasure (Finset.Icc 1 (safeLevel R)) (harmonicWeight W) (logPoint R))) = _
  rw [integral_pi_empiricalMeasure k (Finset.Icc 1 (safeLevel R)) (harmonicWeight W)
    (logPoint R) (fun n hn => harmonicWeight_nonneg W n)
    (by change 0 < harmonicSum W (safeLevel R)
        have h := one_le_harmonicSum (W := W) (show 1 ≤ safeLevel R by
          have := safeLevel_ge_two R; omega)
        linarith)]
  rw [safeLevel_eq hR]
  unfold independentBoxSum sampleBox boxTuples sampledY logPoint
  rw [safeLevel_eq hR]
  rfl

/-- Independent box averages converge to the unit-cube integral for every
bounded continuous test. -/
theorem tendsto_independentBox_average (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (F : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun X : ℕ => independentBoxSum k (level δ X) (wheel X) F /
      harmonicSum (wheel X) (level δ X) ^ k) atTop
      (𝓝 (∫ z in cube k, F z)) := by
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_wheelEmpirical_pi k δ hδ)) F
  rw [uniform01_pi_eq_cube] at hlim
  apply hlim.congr'
  filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
  exact wheelEmpirical_pi_integral k (wheel X) (level δ X) hX F

/-- On the natural wheel-density/logarithmic scale the same independent box
sum converges to the unit-cube integral. -/
theorem tendsto_independentBox_density_normalized (k : ℕ) (δ : ℝ) (hδ : δ < 1 / 4)
    (F : (Fin k → ℝ) →ᵇ ℝ) :
    Tendsto (fun X : ℕ => independentBoxSum k (level δ X) (wheel X) F /
      (((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)) ^ k))
      atTop (𝓝 (∫ z in cube k, F z)) := by
  have havg := tendsto_independentBox_average k δ hδ F
  have hmass := tendsto_wheel_harmonic_powerCutoff δ 1 hδ (by norm_num) le_rfl
  have hcut1 (R : ℕ) : powerCutoff 1 R = R := by rw [powerCutoff_eq_floor]; simp
  simp_rw [hcut1] at hmass
  have hprod := havg.mul (hmass.pow k)
  have hprod' : Tendsto (fun X : ℕ =>
      (independentBoxSum k (level δ X) (wheel X) F /
        harmonicSum (wheel X) (level δ X) ^ k) *
      (harmonicSum (wheel X) (level δ X) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))) ^ k)
      atTop (𝓝 (∫ z in cube k, F z)) := by simpa using hprod
  apply hprod'.congr'
  filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 1] with X hX
  have hH : 0 < harmonicSum (wheel X) (level δ X) := by
    linarith [one_le_harmonicSum (W := wheel X) hX]
  have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
  have hφ : (0 : ℝ) < (wheel X).totient := by
    exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
  have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
  rw [div_pow]
  field_simp

#print axioms uniform01_pi_eq_cube
#print axioms tendsto_wheelEmpirical_pi
#print axioms wheelEmpirical_pi_integral
#print axioms tendsto_independentBox_average
#print axioms tendsto_independentBox_density_normalized

end Maynard.WheelProductLimit
