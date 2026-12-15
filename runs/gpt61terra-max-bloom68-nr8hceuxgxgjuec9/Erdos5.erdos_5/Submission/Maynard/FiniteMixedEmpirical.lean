import Submission.Maynard.FiniteProductEmpirical

/-!
# Products of heterogeneous finite empirical measures

A finite product of independently sampled empirical measures with different
coordinate weights is exactly the finite atomic measure on the product box.
The integral identity holds for any real test function and does not require a
limit argument.
-/

open Filter Finset Set MeasureTheory Classical
open scoped Topology ENNReal NNReal BigOperators

namespace Maynard.FiniteMixedEmpirical

open Maynard.FiniteEmpirical Maynard.FiniteProductEmpirical

variable {α : Type*} [DecidableEq α]

/-- Atomic box measure with coordinate-dependent weights. -/
noncomputable def mixedBoxMeasure (k : ℕ) (s : Finset α) (w : Fin k → α → ℝ)
    (x : α → ℝ) : Measure (Fin k → ℝ) :=
  ∑ u ∈ sampleBox k s,
    (∏ i : Fin k, ENNReal.ofReal (w i (u i) / ∑ b ∈ s, w i b)) •
      Measure.dirac (fun i => x (u i))

/-- Exact equality of the product measure with its finite atomic expansion. -/
theorem pi_mixedEmpiricalMeasure_eq_box (k : ℕ) (s : Finset α)
    (w : Fin k → α → ℝ) (x : α → ℝ)
    (hw : ∀ i a, a ∈ s → 0 ≤ w i a) (htotal : ∀ i, 0 < ∑ a ∈ s, w i a) :
    Measure.pi (fun i : Fin k => empiricalMeasure s (w i) x) = mixedBoxMeasure k s w x := by
  letI : ∀ i : Fin k, IsProbabilityMeasure (empiricalMeasure s (w i) x) :=
    fun i => empiricalMeasure_probability s (w i) x (fun a ha => hw i a ha) (htotal i)
  apply Measure.pi_eq
  intro t ht
  unfold mixedBoxMeasure
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ u ∈ sampleBox k s, ∏ i : Fin k,
        if x (u i) ∈ t i then ENNReal.ofReal (w i (u i) / ∑ b ∈ s, w i b) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      by_cases h : ∀ i, x (u i) ∈ t i
      · simp [Set.indicator, h]
      · simp [Set.indicator, h]
    _ = ∏ i : Fin k, ∑ a ∈ s,
        if x a ∈ t i then ENNReal.ofReal (w i a / ∑ b ∈ s, w i b) else 0 := by
      unfold sampleBox
      exact Finset.sum_prod_piFinset s (fun i a =>
        if x a ∈ t i then ENNReal.ofReal (w i a / ∑ b ∈ s, w i b) else 0)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold empiricalMeasure
      rw [Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases h : x a ∈ t i <;> simp [Set.indicator, h]

/-- Exact normalized finite-sum formula for heterogeneous empirical
products. -/
theorem integral_pi_mixedEmpiricalMeasure (k : ℕ) (s : Finset α)
    (w : Fin k → α → ℝ) (x : α → ℝ)
    (hw : ∀ i a, a ∈ s → 0 ≤ w i a) (htotal : ∀ i, 0 < ∑ a ∈ s, w i a)
    (F : (Fin k → ℝ) → ℝ) :
    (∫ z, F z ∂Measure.pi (fun i : Fin k => empiricalMeasure s (w i) x)) =
      (∑ u ∈ sampleBox k s, (∏ i : Fin k, w i (u i)) * F (fun i => x (u i))) /
        ∏ i : Fin k, ∑ a ∈ s, w i a := by
  rw [pi_mixedEmpiricalMeasure_eq_box k s w x hw htotal]
  unfold mixedBoxMeasure
  rw [integral_finsetSum_measure]
  · calc
      _ = ∑ u ∈ sampleBox k s,
          (∏ i : Fin k, (w i (u i) / ∑ b ∈ s, w i b)) * F (fun i => x (u i)) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hu' := Fintype.mem_piFinset.mp hu
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_prod]
        have hp : (∏ i : Fin k, (ENNReal.ofReal (w i (u i) / ∑ b ∈ s, w i b)).toReal) =
            ∏ i : Fin k, w i (u i) / ∑ b ∈ s, w i b := by
          apply Finset.prod_congr rfl
          intro i hi
          exact ENNReal.toReal_ofReal (div_nonneg (hw i (u i) (hu' i)) (htotal i).le)
        rw [hp]
        rfl
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.prod_div_distrib]
        ring
  · intro u hu
    apply (integrable_dirac (by simp)).smul_measure
    exact ENNReal.prod_ne_top (fun i hi => ENNReal.ofReal_ne_top)

#print axioms pi_mixedEmpiricalMeasure_eq_box
#print axioms integral_pi_mixedEmpiricalMeasure

end Maynard.FiniteMixedEmpirical
