import Submission.Maynard.PrimeEffectiveDifference
import Submission.Maynard.LogEmpirical
import Submission.Maynard.WeakCDF

/-!
# Weak logarithmic distribution for the effective prime-slice weight

The effective outer weight `g(n)n²/φ(n)^4`, restricted to squarefree
wheel-coprime integers, has the same normalized logarithmic cumulative and
weak limits as the reciprocal-totient weight.  This follows from the
verified `ℓ¹` discrepancy bound and the scalar wheel distribution.  It is a
one-dimensional input toward, not the evaluation of, the prime slice.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Maynard.EffectiveWheelEmpirical

open Maynard.PrimeEffectiveWeight Maynard.PrimeEffectiveDifference Maynard.LogEmpirical
open Maynard.FiniteEmpirical Maynard.WheelEmpirical Maynard.WheelLogDistribution
open Maynard.WeakCDF Maynard.CollisionBudget Maynard.GrowingWheel
open GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- Finite scalar sum of the prime effective weight. -/
noncomputable def effectiveSum (W R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 R, effectiveWeight W n

theorem effectiveWeight_one (W : ℕ) : effectiveWeight W 1 = 1 := by
  simp [effectiveWeight, effective_one, squarefree_one, Nat.coprime_one_right]

theorem one_le_effectiveSum {W R : ℕ} (hR : 1 ≤ R) : 1 ≤ effectiveSum W R := by
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  have h := Finset.single_le_sum (fun n hn => effectiveWeight_nonneg W n) h1
  simpa [effectiveSum, effectiveWeight_one] using h

/-- Probability measure of normalized logarithms under the effective outer
weight. -/
noncomputable def effectiveEmpirical (W R : ℕ) : ProbabilityMeasure ℝ :=
  empirical (Finset.Icc 1 (safeLevel R)) (effectiveWeight W) (logPoint R)
    (fun n hn => effectiveWeight_nonneg W n)
    (by change 0 < effectiveSum W (safeLevel R)
        exact lt_of_lt_of_le (by norm_num) (one_le_effectiveSum (by
          have := safeLevel_ge_two R; omega)))

/-- The normalized effective scalar sum through `⌊R^t⌋₊` tends to `t`. -/
theorem tendsto_effectiveSum_powerCutoff (δ t : ℝ) (hδ : δ < 1 / 4)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun X : ℕ =>
      effectiveSum (wheel X) (powerCutoff t (level δ X)) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 t) := by
  have hdiff := tendsto_effective_sub_harmonic_relative (level δ)
  have herr : Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Icc 1 (powerCutoff t (level δ X)),
        (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n)) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 0) := by
    apply squeeze_zero' ?_ ?_ hdiff
    · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2] with X hD
      have hW2 : 2 ∣ wheel X := (primorial_contains_small_primes (wheelDepth X)) 2 (by norm_num) hD
      have hs0 : 0 ≤ ∑ n ∈ Finset.Icc 1 (powerCutoff t (level δ X)),
          (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n) :=
        Finset.sum_nonneg (fun n hn => sub_nonneg.mpr (harmonicWeight_le_effectiveWeight hW2))
      exact div_nonneg hs0 (mul_nonneg (by positivity) (by have := logScale_ge_one (level δ X); linarith))
    · filter_upwards [tendsto_wheelDepth.eventually_ge_atTop 2,
        (tendsto_level_atTop δ hδ).eventually_ge_atTop 1] with X hD hR
      have hW2 : 2 ∣ wheel X := (primorial_contains_small_primes (wheelDepth X)) 2 (by norm_num) hD
      have hN : powerCutoff t (level δ X) ≤ level δ X := powerCutoff_le_self ht1 hR
      have hsub : Finset.Icc 1 (powerCutoff t (level δ X)) ⊆ Finset.Icc 1 (level δ X) := by
        intro n hn
        have hn' := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨hn'.1, hn'.2.trans hN⟩
      have hsum : (∑ n ∈ Finset.Icc 1 (powerCutoff t (level δ X)),
          (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n)) ≤
          ∑ n ∈ Finset.Icc 1 (level δ X),
            (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro n hn hnot
        exact sub_nonneg.mpr (harmonicWeight_le_effectiveWeight hW2)
      exact div_le_div_of_nonneg_right hsum (mul_nonneg (by positivity) (by
        have := logScale_ge_one (level δ X); linarith))
  have hbase := tendsto_wheel_harmonic_powerCutoff δ t hδ ht0 ht1
  have hlim := hbase.add herr
  have hlim' : Tendsto (fun X : ℕ =>
      harmonicSum (wheel X) (powerCutoff t (level δ X)) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)) +
      (∑ n ∈ Finset.Icc 1 (powerCutoff t (level δ X)),
        (effectiveWeight (wheel X) n - harmonicWeight (wheel X) n)) /
        ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X)))
      atTop (𝓝 t) := by simpa only [add_zero] using hlim
  apply hlim'.congr'
  filter_upwards [] with X
  unfold effectiveSum harmonicSum
  rw [Finset.sum_sub_distrib]
  ring

/-- Pointwise CDF convergence of the effective logarithmic empirical
measure to uniform measure on `[0,1]`. -/
theorem tendsto_effectiveEmpirical_cdf_real (δ : ℝ) (hδ : δ < 1 / 4) (t : ℝ) :
    Tendsto (fun X : ℕ => ((effectiveEmpirical (wheel X) (level δ X) :
      ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t)) atTop
      (𝓝 (((uniform01 : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t))) := by
  rw [uniform01_cdf_real]
  by_cases ht0 : t < 0
  · have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have htarget : max (min t 1) 0 = 0 := max_eq_right ((min_le_left _ _).trans ht0.le)
    rw [htarget]
    apply hlim.congr'
    filter_upwards [] with X
    change (0 : ℝ) = (empiricalMeasure (Finset.Icc 1 (safeLevel (level δ X)))
      (effectiveWeight (wheel X)) (logPoint (level δ X))).real (Set.Iic t)
    symm
    apply empirical_log_cdf_of_lt_zero _ (fun n hn => effectiveWeight_nonneg _ _)
    · change 0 < effectiveSum (wheel X) (safeLevel (level δ X))
      linarith [one_le_effectiveSum (W := wheel X) (show 1 ≤ safeLevel (level δ X) by
        have := safeLevel_ge_two (level δ X); omega)]
    · exact ht0
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases ht1 : 1 ≤ t
    · have hlim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have htarget : max (min t 1) 0 = 1 := by rw [min_eq_right ht1, max_eq_left (by norm_num)]
      rw [htarget]
      apply hlim.congr'
      filter_upwards [] with X
      change (1 : ℝ) = (empiricalMeasure (Finset.Icc 1 (safeLevel (level δ X)))
        (effectiveWeight (wheel X)) (logPoint (level δ X))).real (Set.Iic t)
      symm
      apply empirical_log_cdf_of_one_le _ (fun n hn => effectiveWeight_nonneg _ _)
      · change 0 < effectiveSum (wheel X) (safeLevel (level δ X))
        linarith [one_le_effectiveSum (W := wheel X) (show 1 ≤ safeLevel (level δ X) by
          have := safeLevel_ge_two (level δ X); omega)]
      · exact ht1
    · have ht1' : t ≤ 1 := le_of_not_ge ht1
      have htarget : max (min t 1) 0 = t := by rw [min_eq_left ht1', max_eq_left ht0']
      rw [htarget]
      have hnum := tendsto_effectiveSum_powerCutoff δ t hδ ht0' ht1'
      have hden := tendsto_effectiveSum_powerCutoff δ 1 hδ (by norm_num) le_rfl
      have hcut1 (R : ℕ) : powerCutoff 1 R = R := by rw [powerCutoff_eq_floor]; simp
      simp_rw [hcut1] at hden
      have hratio := hnum.div hden (by norm_num)
      have hratio' : Tendsto (fun X : ℕ =>
          (effectiveSum (wheel X) (powerCutoff t (level δ X)) /
            ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))) /
          (effectiveSum (wheel X) (level δ X) /
            ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))))
          atTop (𝓝 t) := by simpa only [Pi.div_def, div_one] using hratio
      apply hratio'.congr'
      filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      change _ = (empiricalMeasure (Finset.Icc 1 (safeLevel (level δ X)))
        (effectiveWeight (wheel X)) (logPoint (level δ X))).real (Set.Iic t)
      rw [empirical_log_cdf _ (fun n hn => effectiveWeight_nonneg _ _)
        (by change 0 < effectiveSum (wheel X) (safeLevel (level δ X))
            linarith [one_le_effectiveSum (W := wheel X) (show 1 ≤ safeLevel (level δ X) by
              have := safeLevel_ge_two (level δ X); omega)]) ht1', safeLevel_eq hX]
      change _ = effectiveSum (wheel X) (powerCutoff t (level δ X)) /
        effectiveSum (wheel X) (level δ X)
      have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
      have hφ : (0 : ℝ) < (wheel X).totient := by
        exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
      have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
      field_simp

/-- The effective prime-slice logarithmic empirical measures converge
weakly to uniform measure on `[0,1]`. -/
theorem tendsto_effectiveEmpirical (δ : ℝ) (hδ : δ < 1 / 4) :
    Tendsto (fun X : ℕ => effectiveEmpirical (wheel X) (level δ X)) atTop (𝓝 uniform01) :=
  tendsto_probability_of_real_cdf _ _ (tendsto_effectiveEmpirical_cdf_real δ hδ)

#print axioms tendsto_effectiveSum_powerCutoff
#print axioms tendsto_effectiveEmpirical_cdf_real
#print axioms tendsto_effectiveEmpirical

end Maynard.EffectiveWheelEmpirical
