import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite weighted empirical probability measures

A finite nonnegative weight family with positive total mass defines a
probability measure supported on its sample points.  Its real set masses
and integrals are the expected normalized finite sums.  This independent
measure-theoretic infrastructure will be used for the logarithmic divisor
weights and their finite products.
-/

open Filter Finset Set MeasureTheory Classical
open scoped Topology ENNReal NNReal

namespace Maynard.FiniteEmpirical

variable {α : Type*} [DecidableEq α]

/-- Weighted finite sum of Dirac masses, normalized by its total weight. -/
noncomputable def empiricalMeasure (s : Finset α) (w : α → ℝ) (x : α → ℝ) : Measure ℝ :=
  ∑ a ∈ s, ENNReal.ofReal (w a / ∑ b ∈ s, w b) • Measure.dirac (x a)

/-- Exact value of the empirical measure as an `ofReal` finite sum. -/
theorem empiricalMeasure_apply (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) (t : Set ℝ) :
    empiricalMeasure s w x t = ENNReal.ofReal
      (∑ a ∈ s, if x a ∈ t then w a / ∑ b ∈ s, w b else 0) := by
  classical
  unfold empiricalMeasure
  rw [Measure.finset_sum_apply, ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [Measure.smul_apply, Measure.dirac_apply]
    by_cases hx : x a ∈ t <;> simp [hx, Set.indicator, smul_eq_mul]
  · intro a ha
    split_ifs
    · exact div_nonneg (hw a ha) htotal.le
    · norm_num

/-- The empirical measure has mass one. -/
theorem empiricalMeasure_probability (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) :
    IsProbabilityMeasure (empiricalMeasure s w x) := by
  constructor
  rw [empiricalMeasure_apply s w x hw htotal]
  simp only [Set.mem_univ, if_true, ← Finset.sum_div]
  rw [div_self (ne_of_gt htotal)]
  exact ENNReal.ofReal_one

/-- Bundled empirical probability measure. -/
noncomputable def empirical (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) : ProbabilityMeasure ℝ :=
  ⟨empiricalMeasure s w x, empiricalMeasure_probability s w x hw htotal⟩

/-- Its real mass on an arbitrary set is the normalized weight of the sample
points in that set. -/
theorem empirical_real_apply (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) (t : Set ℝ) :
    (empiricalMeasure s w x).real t =
      (∑ a ∈ s, if x a ∈ t then w a else 0) / ∑ a ∈ s, w a := by
  rw [Measure.real_def, empiricalMeasure_apply s w x hw htotal, ENNReal.toReal_ofReal]
  · rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hx : x a ∈ t <;> simp [hx]
  · apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact div_nonneg (hw a ha) htotal.le
    · norm_num

/-- Integration against the empirical measure is the normalized finite
weighted sample sum. -/
theorem integral_empiricalMeasure (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) (f : ℝ → ℝ) :
    (∫ z, f z ∂empiricalMeasure s w x) =
      (∑ a ∈ s, w a * f (x a)) / ∑ a ∈ s, w a := by
  classical
  unfold empiricalMeasure
  rw [integral_finsetSum_measure]
  · calc
      _ = ∑ a ∈ s, (w a / ∑ b ∈ s, w b) * f (x a) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal (div_nonneg (hw a ha) htotal.le)]
        rfl
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a ha
        ring
  · intro a ha
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

#print axioms empiricalMeasure_apply
#print axioms empiricalMeasure_probability
#print axioms empirical_real_apply
#print axioms integral_empiricalMeasure

end Maynard.FiniteEmpirical
