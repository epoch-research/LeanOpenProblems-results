import Submission.Maynard.WheelEmpirical

/-!
# CDFs for arbitrary nonnegative logarithmic samples

For any nonnegative finite weights, the empirical cumulative distribution
at `t ≤ 1` is the ratio of the weight sum up to `⌊R^t⌋₊` to the full weight
sum.  Outside the unit interval the CDF is identically zero or one.  These
are exact finite identities independent of the arithmetic nature of the
weights.
-/

open Filter Finset Set MeasureTheory Real Classical
open scoped Topology ENNReal NNReal

namespace Maynard.LogEmpirical

open Maynard.FiniteEmpirical Maynard.WheelEmpirical Maynard.WheelLogDistribution

/-- Exact CDF of arbitrary nonnegative weights sampled at normalized logs. -/
theorem empirical_log_cdf {R : ℕ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Icc 1 (safeLevel R), 0 ≤ w n)
    (htotal : 0 < ∑ n ∈ Finset.Icc 1 (safeLevel R), w n)
    {t : ℝ} (ht : t ≤ 1) :
    (empiricalMeasure (Finset.Icc 1 (safeLevel R)) w (logPoint R)).real (Set.Iic t) =
      (∑ n ∈ Finset.Icc 1 (powerCutoff t (safeLevel R)), w n) /
        ∑ n ∈ Finset.Icc 1 (safeLevel R), w n := by
  let Q := safeLevel R
  let N := powerCutoff t Q
  have hQ : 1 ≤ Q := by dsimp [Q]; have := safeLevel_ge_two R; omega
  have hN : N ≤ Q := powerCutoff_le_self ht hQ
  rw [empirical_real_apply _ _ _ hw htotal]
  change (∑ n ∈ Finset.Icc 1 Q, if logPoint R n ≤ t then w n else 0) /
    (∑ n ∈ Finset.Icc 1 Q, w n) = (∑ n ∈ Finset.Icc 1 N, w n) / _
  congr 1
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

/-- Below zero the logarithmic empirical CDF vanishes. -/
theorem empirical_log_cdf_of_lt_zero {R : ℕ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Icc 1 (safeLevel R), 0 ≤ w n)
    (htotal : 0 < ∑ n ∈ Finset.Icc 1 (safeLevel R), w n)
    {t : ℝ} (ht : t < 0) :
    (empiricalMeasure (Finset.Icc 1 (safeLevel R)) w (logPoint R)).real (Set.Iic t) = 0 := by
  rw [empirical_real_apply _ _ _ hw htotal]
  change (∑ n ∈ Finset.Icc 1 (safeLevel R), if logPoint R n ≤ t then w n else 0) /
    (∑ n ∈ Finset.Icc 1 (safeLevel R), w n) = 0
  have hz : (∑ n ∈ Finset.Icc 1 (safeLevel R), if logPoint R n ≤ t then w n else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hnot : ¬ logPoint R n ≤ t := by linarith [logPoint_nonneg R n]
    simp [hnot]
  rw [hz, zero_div]

/-- At and above one the logarithmic empirical CDF is one. -/
theorem empirical_log_cdf_of_one_le {R : ℕ} (w : ℕ → ℝ)
    (hw : ∀ n ∈ Finset.Icc 1 (safeLevel R), 0 ≤ w n)
    (htotal : 0 < ∑ n ∈ Finset.Icc 1 (safeLevel R), w n)
    {t : ℝ} (ht : 1 ≤ t) :
    (empiricalMeasure (Finset.Icc 1 (safeLevel R)) w (logPoint R)).real (Set.Iic t) = 1 := by
  rw [empirical_real_apply _ _ _ hw htotal]
  change (∑ n ∈ Finset.Icc 1 (safeLevel R), if logPoint R n ≤ t then w n else 0) /
    (∑ n ∈ Finset.Icc 1 (safeLevel R), w n) = 1
  have heq : (∑ n ∈ Finset.Icc 1 (safeLevel R),
      if logPoint R n ≤ t then w n else 0) = ∑ n ∈ Finset.Icc 1 (safeLevel R), w n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [if_pos ((logPoint_le_one hn).trans ht)]
  rw [heq]
  exact div_self (ne_of_gt htotal)

#print axioms empirical_log_cdf
#print axioms empirical_log_cdf_of_lt_zero
#print axioms empirical_log_cdf_of_one_le

end Maynard.LogEmpirical
