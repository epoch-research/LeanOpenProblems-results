import Submission.Maynard.WheelLogDistribution
import Submission.Maynard.FiniteEmpirical

/-!
# Empirical probability measure of wheel logarithms

The reciprocal-totient weights at normalized logarithms define a finite
probability measure on `[0,1]`.  Its cumulative distribution converges
pointwise to that of Lebesgue measure on `[0,1]` along the explicit growing
wheel and fixed-power sieve level.  This is still a one-dimensional
statement; no prime-gap result follows from it alone.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped Topology ENNReal NNReal

namespace Maynard.WheelEmpirical

open Maynard.FiniteEmpirical Maynard.WheelLogDistribution Maynard.GrowingWheel
open Maynard.CollisionBudget GPY.Bridge GPY.ScaleBounds GPY.LocalUniformInput

/-- A harmless convention ensuring a positive logarithmic denominator at
small levels. -/
def safeLevel (R : ℕ) : ℕ := max 2 R

noncomputable def logPoint (R n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log (safeLevel R : ℝ)

theorem safeLevel_ge_two (R : ℕ) : 2 ≤ safeLevel R := le_max_left _ _

theorem safeLevel_eq {R : ℕ} (hR : 2 ≤ R) : safeLevel R = R := max_eq_right hR

theorem log_safeLevel_pos (R : ℕ) : 0 < Real.log (safeLevel R : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (show 1 < safeLevel R by have := safeLevel_ge_two R; omega)

/-- The scalar harmonic sum always contains the weight of `1`. -/
theorem one_le_harmonicSum {W R : ℕ} (hR : 1 ≤ R) : 1 ≤ harmonicSum W R := by
  have h1 : 1 ∈ Finset.Icc 1 R := Finset.mem_Icc.mpr ⟨le_rfl, hR⟩
  have h := Finset.single_le_sum (fun n hn => harmonicWeight_nonneg W n) h1
  simpa [harmonicSum, harmonicWeight, squarefree_one, Nat.coprime_one_right] using h

/-- The probability measure with wheel-restricted reciprocal-totient weights
at the normalized log coordinates. -/
noncomputable def wheelEmpirical (W R : ℕ) : ProbabilityMeasure ℝ :=
  empirical (Finset.Icc 1 (safeLevel R)) (harmonicWeight W) (logPoint R)
    (fun n hn => harmonicWeight_nonneg W n)
    (by change 0 < harmonicSum W (safeLevel R)
        exact lt_of_lt_of_le (by norm_num) (one_le_harmonicSum (by
          have := safeLevel_ge_two R; omega)))

/-- Lebesgue probability measure on the closed unit interval, as a measure
on the real line. -/
noncomputable def uniform01 : ProbabilityMeasure ℝ := by
  refine ⟨(volume : Measure ℝ).restrict (Set.Icc 0 1), ⟨?_⟩⟩
  simp [Measure.restrict_apply, Real.volume_Icc]

theorem uniform01_cdf_real (t : ℝ) :
    ((uniform01 : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t) =
      max (min t 1) 0 := by
  have hset : Set.Iic t ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min t 1) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
    tauto
  change ((volume : Measure ℝ).restrict (Set.Icc 0 1)).real (Set.Iic t) = _
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc]
  simpa using (ENNReal.toReal_ofReal' (r := min t 1))

theorem logPoint_nonneg (R n : ℕ) : 0 ≤ logPoint R n :=
  div_nonneg (Real.log_natCast_nonneg n) (log_safeLevel_pos R).le

theorem logPoint_le_one {R n : ℕ} (hn : n ∈ Finset.Icc 1 (safeLevel R)) :
    logPoint R n ≤ 1 := by
  have hn' := Finset.mem_Icc.mp hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnle : (n : ℝ) ≤ safeLevel R := by exact_mod_cast hn'.2
  unfold logPoint
  exact (div_le_one (log_safeLevel_pos R)).2 (Real.log_le_log hnpos hnle)

/-- The logarithmic sample is at most `t` exactly when the divisor is at
most the floored power cutoff. -/
theorem logPoint_le_iff_powerCutoff {R n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    logPoint R n ≤ t ↔ n ≤ powerCutoff t (safeLevel R) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hQpos : (0 : ℝ) < safeLevel R := by exact_mod_cast
    (show 0 < safeLevel R by have := safeLevel_ge_two R; omega)
  have hpow : 0 < (safeLevel R : ℝ) ^ t := Real.rpow_pos_of_pos hQpos t
  unfold logPoint
  rw [div_le_iff₀ (log_safeLevel_pos R), ← Real.log_rpow hQpos,
    Real.log_le_log_iff hnpos hpow, powerCutoff_eq_floor,
    Nat.le_floor_iff hpow.le]

/-- On `[0,1]`, the empirical CDF is exactly the truncated scalar harmonic
sum divided by the full scalar sum. -/
theorem wheelEmpirical_cdf_real {W R : ℕ} {t : ℝ} (ht1 : t ≤ 1) :
    ((wheelEmpirical W R : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t) =
      harmonicSum W (powerCutoff t (safeLevel R)) / harmonicSum W (safeLevel R) := by
  let Q := safeLevel R
  let N := powerCutoff t Q
  have hQ : 1 ≤ Q := by dsimp [Q]; have := safeLevel_ge_two R; omega
  have hN : N ≤ Q := powerCutoff_le_self ht1 hQ
  change (empiricalMeasure (Finset.Icc 1 Q) (harmonicWeight W) (logPoint R)).real
    (Set.Iic t) = harmonicSum W N / harmonicSum W Q
  rw [empirical_real_apply _ _ _ (fun n hn => harmonicWeight_nonneg W n)
    (by change 0 < harmonicSum W Q; linarith [one_le_harmonicSum (W := W) hQ])]
  change (∑ n ∈ Finset.Icc 1 Q, if logPoint R n ≤ t then harmonicWeight W n else 0) /
    harmonicSum W Q = _
  have hsum : (∑ n ∈ Finset.Icc 1 Q,
      if logPoint R n ≤ t then harmonicWeight W n else 0) = harmonicSum W N := by
    rw [← Finset.sum_filter]
    have hfilter : (Finset.Icc 1 Q).filter (fun n => logPoint R n ≤ t) = Finset.Icc 1 N := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, hnQ⟩, hlog⟩
        exact ⟨hn1, (logPoint_le_iff_powerCutoff hn1 t).mp hlog⟩
      · rintro ⟨hn1, hnN⟩
        exact ⟨⟨hn1, hnN.trans hN⟩, (logPoint_le_iff_powerCutoff hn1 t).mpr hnN⟩
    rw [hfilter]
    rfl
  rw [hsum]

/-- Below zero the empirical CDF is identically zero. -/
theorem wheelEmpirical_cdf_real_of_lt_zero (W R : ℕ) {t : ℝ} (ht : t < 0) :
    ((wheelEmpirical W R : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t) = 0 := by
  have ht1 : t ≤ 1 := by linarith
  rw [wheelEmpirical_cdf_real ht1]
  have hN : powerCutoff t (safeLevel R) = 0 := by
    rw [powerCutoff_eq_floor]
    apply Nat.floor_eq_zero.mpr
    have hQ1 : (1 : ℝ) < safeLevel R := by exact_mod_cast
      (show 1 < safeLevel R by have := safeLevel_ge_two R; omega)
    have hpow := Real.rpow_lt_one_of_one_lt_of_neg hQ1 ht
    exact hpow
  simp [hN, harmonicSum]

/-- At and above one the empirical CDF is identically one. -/
theorem wheelEmpirical_cdf_real_of_one_le (W R : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    ((wheelEmpirical W R : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t) = 1 := by
  let Q := safeLevel R
  have hQ : 1 ≤ Q := by dsimp [Q]; have := safeLevel_ge_two R; omega
  change (empiricalMeasure (Finset.Icc 1 Q) (harmonicWeight W) (logPoint R)).real
    (Set.Iic t) = 1
  rw [empirical_real_apply _ _ _ (fun n hn => harmonicWeight_nonneg W n)
    (by change 0 < harmonicSum W Q; linarith [one_le_harmonicSum (W := W) hQ])]
  have hsum : (∑ n ∈ Finset.Icc 1 Q,
      if logPoint R n ∈ Set.Iic t then harmonicWeight W n else 0) = harmonicSum W Q := by
    unfold harmonicSum
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Set.mem_Iic, if_pos ((logPoint_le_one hn).trans ht)]
  change (∑ n ∈ Finset.Icc 1 Q,
      if logPoint R n ∈ Set.Iic t then harmonicWeight W n else 0) / harmonicSum W Q = 1
  rw [hsum]
  exact div_self (ne_of_gt (by linarith [one_le_harmonicSum (W := W) hQ]))

/-- Pointwise convergence of the scalar empirical CDF on all real inputs. -/
theorem tendsto_wheelEmpirical_cdf_real (δ : ℝ) (hδ : δ < 1 / 4) (t : ℝ) :
    Tendsto (fun X : ℕ => ((wheelEmpirical (wheel X) (level δ X) :
      ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t)) atTop
      (𝓝 (((uniform01 : ProbabilityMeasure ℝ) : Measure ℝ).real (Set.Iic t))) := by
  rw [uniform01_cdf_real]
  by_cases ht0 : t < 0
  · have hlim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    have htarget : max (min t 1) 0 = 0 := max_eq_right ((min_le_left _ _).trans ht0.le)
    rw [htarget]
    apply hlim.congr'
    filter_upwards [] with X
    exact (wheelEmpirical_cdf_real_of_lt_zero _ _ ht0).symm
  · have ht0' : 0 ≤ t := le_of_not_gt ht0
    by_cases ht1 : 1 ≤ t
    · have hlim : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have htarget : max (min t 1) 0 = 1 := by rw [min_eq_right ht1, max_eq_left (by norm_num)]
      rw [htarget]
      apply hlim.congr'
      filter_upwards [] with X
      exact (wheelEmpirical_cdf_real_of_one_le _ _ ht1).symm
    · have ht1' : t ≤ 1 := le_of_not_ge ht1
      have htarget : max (min t 1) 0 = t := by rw [min_eq_left ht1', max_eq_left ht0']
      rw [htarget]
      have hnum := tendsto_wheel_harmonic_powerCutoff δ t hδ ht0' ht1'
      have hden := tendsto_wheel_harmonic_powerCutoff δ 1 hδ (by norm_num) le_rfl
      have hcut1 (R : ℕ) : powerCutoff 1 R = R := by rw [powerCutoff_eq_floor]; simp
      simp_rw [hcut1] at hden
      have hratio := hnum.div hden (by norm_num)
      have hratio' : Tendsto (fun X : ℕ =>
          (harmonicSum (wheel X) (powerCutoff t (level δ X)) /
            ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))) /
          (harmonicSum (wheel X) (level δ X) /
            ((((wheel X).totient : ℝ) / (wheel X : ℝ)) * logScale (level δ X))))
          atTop (𝓝 t) := by simpa only [Pi.div_def, div_one] using hratio
      apply hratio'.congr'
      filter_upwards [(tendsto_level_atTop δ hδ).eventually_ge_atTop 2] with X hX
      rw [wheelEmpirical_cdf_real ht1', safeLevel_eq hX]
      have hW : (0 : ℝ) < wheel X := by exact_mod_cast (wheel_properties X).1
      have hφ : (0 : ℝ) < (wheel X).totient := by
        exact_mod_cast (Nat.totient_pos.mpr (wheel_properties X).1)
      have hL : 0 < logScale (level δ X) := by have := logScale_ge_one (level δ X); linarith
      field_simp

#print axioms wheelEmpirical_cdf_real
#print axioms uniform01_cdf_real
#print axioms tendsto_wheelEmpirical_cdf_real

end Maynard.WheelEmpirical
