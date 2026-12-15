import Submission.Maynard.CoefficientInversion

/-!
# Exact diagonal for sampled Maynard weights

The independent-coordinate mass quadratic form for the actual inverse
coefficients is exactly the finite reciprocal-totient square sum of the
chosen `y` values.  The true separated mass form differs from it by the
explicit signed cross-coordinate collision form.  No estimate of that
collision or asymptotic evaluation of the sum is asserted.
-/

open Finset
open scoped BigOperators

namespace Maynard.SampledDiagonal

open Maynard.CoefficientSupport Maynard.IdealDiagonal Maynard.DualDiagonal
open Maynard.CoefficientInversion Maynard.SeparatedForms GPY.DivisorHarmonic

/-- Exact independent-coordinate diagonal for arbitrary data on a valid
finite `y` support. -/
theorem idealMassForm_coefficient {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) :
    idealMassForm (validVectors k R W) (coefficient Y y) =
      ∑ u ∈ Y, (y u) ^ 2 / vectorPhi u := by
  classical
  let D := validVectors k R W
  have hbox : D ⊆ boxTuples k R := fun d hd => (Finset.mem_filter.mp hd).1
  have hp : ∀ d ∈ D, ∀ i, 0 < d i := fun d hd => (mem_validVectors_iff.mp hd).1
  have hb : ∀ d ∈ D, ∀ i, d i ≤ R := by
    intro d hd i
    exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hbox hd) i)).2
  have hs : ∀ d ∈ D, Squarefree (∏ i, d i) :=
    fun d hd => (mem_validVectors_iff.mp hd).2.2.1
  rw [idealMassForm_eq_y_diagonal D (coefficient Y y) hp hb hs]
  change (∑ u ∈ boxTuples k R,
    (dualY (validVectors k R W) (coefficient Y y) u) ^ 2 / vectorPhi u) = _
  simp_rw [dualY_coefficient Y y hY]
  have hYbox : Y ⊆ boxTuples k R := hY.trans hbox
  calc
    _ = ∑ u ∈ boxTuples k R, if u ∈ Y then (y u) ^ 2 / vectorPhi u else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      by_cases h : u ∈ Y <;> simp [h]
    _ = _ := by
      symm
      calc
        _ = ∑ u ∈ Y, if u ∈ Y then (y u) ^ 2 / vectorPhi u else 0 := by
          apply Finset.sum_congr rfl
          intro u hu
          simp [hu]
        _ = ∑ u ∈ boxTuples k R, if u ∈ Y then (y u) ^ 2 / vectorPhi u else 0 := by
          apply Finset.sum_subset hYbox
          intro u hu hun
          simp [hun]

/-- The true separated mass is the exact `y`-diagonal minus the explicit
signed cross-coordinate collision. -/
theorem massForm_coefficient {k R W : ℕ}
    (Y : Finset (Fin k → ℕ)) (y : (Fin k → ℕ) → ℝ)
    (hY : Y ⊆ validVectors k R W) :
    massForm (validVectors k R W) (coefficient Y y) =
      (∑ u ∈ Y, (y u) ^ 2 / vectorPhi u) -
        collisionForm (validVectors k R W) (coefficient Y y) := by
  have h₁ := idealMassForm_coefficient Y y hY
  have h₂ := idealMassForm_eq_massForm_add_collision
    (validVectors k R W) (coefficient Y y)
  linarith

/-- Specialization to the normalized-log sample of a test function. -/
theorem sampled_idealMassForm {k R W : ℕ} (F : (Fin k → ℝ) → ℝ) :
    idealMassForm (validVectors k R W) (sampledCoefficient R W F) =
      ∑ u ∈ validVectors k R W, (sampledY R F u) ^ 2 / vectorPhi u := by
  exact idealMassForm_coefficient (validVectors k R W) (sampledY R F) (fun _ h => h)

theorem sampled_massForm {k R W : ℕ} (F : (Fin k → ℝ) → ℝ) :
    massForm (validVectors k R W) (sampledCoefficient R W F) =
      (∑ u ∈ validVectors k R W, (sampledY R F u) ^ 2 / vectorPhi u) -
        collisionForm (validVectors k R W) (sampledCoefficient R W F) := by
  exact massForm_coefficient (validVectors k R W) (sampledY R F) (fun _ h => h)

#print axioms idealMassForm_coefficient
#print axioms massForm_coefficient
#print axioms sampled_idealMassForm
#print axioms sampled_massForm

end Maynard.SampledDiagonal
