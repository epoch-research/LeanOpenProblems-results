import Submission.Maynard.FiniteEmpirical

/-!
# Products of finite empirical measures

The product of `k` copies of a finite weighted empirical probability
measure is exactly the finite weighted sum of Dirac masses over the
Cartesian product of its sample indices.  Hence its integral is the
corresponding normalized `k`-fold weighted sum.  This is an exact finite
identity, independent of any limiting argument.
-/

open Filter Finset Set MeasureTheory Classical
open scoped Topology ENNReal NNReal BigOperators

namespace Maynard.FiniteProductEmpirical

open Maynard.FiniteEmpirical

variable {α : Type*} [DecidableEq α]

/-- Product box of sample indices. -/
noncomputable def sampleBox (k : ℕ) (s : Finset α) : Finset (Fin k → α) :=
  Fintype.piFinset (fun _ => s)

/-- The finite atomic measure over the product sample box. -/
noncomputable def boxEmpiricalMeasure (k : ℕ) (s : Finset α) (w : α → ℝ)
    (x : α → ℝ) : Measure (Fin k → ℝ) :=
  ∑ u ∈ sampleBox k s,
    (∏ i : Fin k, ENNReal.ofReal (w (u i) / ∑ b ∈ s, w b)) •
      Measure.dirac (fun i => x (u i))

/-- The atomic box measure is exactly the product of the scalar empirical
measures. -/
theorem pi_empiricalMeasure_eq_box (k : ℕ) (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a) :
    Measure.pi (fun _ : Fin k => empiricalMeasure s w x) = boxEmpiricalMeasure k s w x := by
  letI : IsProbabilityMeasure (empiricalMeasure s w x) :=
    empiricalMeasure_probability s w x hw htotal
  apply Measure.pi_eq
  intro t ht
  unfold boxEmpiricalMeasure
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ u ∈ sampleBox k s, ∏ i : Fin k,
        if x (u i) ∈ t i then ENNReal.ofReal (w (u i) / ∑ b ∈ s, w b) else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul, Finset.prod_ite_zero]
      simp only [Finset.mem_univ, true_implies]
      by_cases h : ∀ i, x (u i) ∈ t i
      · simp [Set.indicator, Set.mem_univ_pi, h]
      · simp [Set.indicator, Set.mem_univ_pi, h]
    _ = ∏ i : Fin k, ∑ a ∈ s,
        if x a ∈ t i then ENNReal.ofReal (w a / ∑ b ∈ s, w b) else 0 := by
      unfold sampleBox
      exact Finset.sum_prod_piFinset s (fun i a =>
        if x a ∈ t i then ENNReal.ofReal (w a / ∑ b ∈ s, w b) else 0)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold empiricalMeasure
      rw [Measure.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Measure.smul_apply, Measure.dirac_apply, smul_eq_mul]
      by_cases h : x a ∈ t i <;> simp [Set.indicator, h]

/-- The integral over the empirical product is the normalized finite
multidimensional sample sum. -/
theorem integral_pi_empiricalMeasure (k : ℕ) (s : Finset α) (w : α → ℝ) (x : α → ℝ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (htotal : 0 < ∑ a ∈ s, w a)
    (F : (Fin k → ℝ) → ℝ) :
    (∫ z, F z ∂Measure.pi (fun _ : Fin k => empiricalMeasure s w x)) =
      (∑ u ∈ sampleBox k s, (∏ i : Fin k, w (u i)) * F (fun i => x (u i))) /
        (∑ a ∈ s, w a) ^ k := by
  rw [pi_empiricalMeasure_eq_box k s w x hw htotal]
  unfold boxEmpiricalMeasure
  rw [integral_finsetSum_measure]
  · calc
      _ = ∑ u ∈ sampleBox k s,
          (∏ i : Fin k, (w (u i) / ∑ b ∈ s, w b)) * F (fun i => x (u i)) := by
        apply Finset.sum_congr rfl
        intro u hu
        have hu' := Fintype.mem_piFinset.mp hu
        rw [integral_smul_measure, integral_dirac, ENNReal.toReal_prod]
        have hp : (∏ i : Fin k, (ENNReal.ofReal (w (u i) / ∑ b ∈ s, w b)).toReal) =
            ∏ i : Fin k, w (u i) / ∑ b ∈ s, w b := by
          apply Finset.prod_congr rfl
          intro i hi
          exact ENNReal.toReal_ofReal (div_nonneg (hw (u i) (hu' i)) htotal.le)
        rw [hp]
        rfl
      _ = _ := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.prod_div_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
  · intro u hu
    apply (integrable_dirac (by simp)).smul_measure
    exact ENNReal.prod_ne_top (fun i hi => ENNReal.ofReal_ne_top)

#print axioms pi_empiricalMeasure_eq_box
#print axioms integral_pi_empiricalMeasure

end Maynard.FiniteProductEmpirical
