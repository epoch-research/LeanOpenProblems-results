import Submission.Maynard.ScaledStep

/-!
# A 767-dimensional seven-layer numerical certificate

We take 766 outer coordinates and independent unscaled cutoff 848.  The
seven Cantelli probability bounds are rational, and their weighted sum
certifies a strict margin after rescaling to dimension 767.  The passage to
the unit simplex and smoothing are proved separately.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ScaledLayerCertificate

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.ProfileVariance
open Maynard.ProductDensity Maynard.SimplexTest Maynard.LayeredWitness Maynard.ScaledStep

/-- Rational good-event probability lower bounds for cutoff 848. -/
noncomputable def probabilityLower (j : Fin 7) : ℝ :=
  ![(90695 / 100000 : ℝ), 90660 / 100000, 90588 / 100000,
    90442 / 100000, 90141 / 100000, 89495 / 100000, 88006 / 100000] j

theorem good_probability_lower (j : Fin 7) :
    probabilityLower j ≤ (Measure.pi (fun _ : Fin 766 => law)).real
      (Maynard.ScaledStep.good 766 848 j) := by
  have hgap : (766 : ℝ) * (109 / 127) < (848 : ℝ) - upper j := by
    fin_cases j <;> norm_num [upper]
  have h := Maynard.Cantelli.product_good_probability_of_variance law (fun t : ℝ => t) law_memLp
    (109 / 127) (1174208 / 241935) ((848 : ℝ) - upper j)
    law_mean (le_of_eq law_variance) 766 hgap
  have hnum : probabilityLower j ≤
      ((848 : ℝ) - upper j - (766 : ℝ) * (109 / 127)) ^ 2 /
        ((766 : ℝ) * (1174208 / 241935) +
          ((848 : ℝ) - upper j - (766 : ℝ) * (109 / 127)) ^ 2) := by
    fin_cases j <;> norm_num [probabilityLower, upper]
  exact hnum.trans h

theorem good_product_integral_lower (j : Fin 7) :
    probabilityLower j * (127 / 320 : ℝ) ^ 766 ≤
      ∫ x in Maynard.ScaledStep.good 766 848 j, productSq 766 x := by
  let z : ℝ := ∫ x in Maynard.ScaledStep.good 766 848 j, productSq 766 x
  have hprob : probabilityLower j ≤ (320 / 127 : ℝ) ^ 766 * z := by
    have heq := product_law_real_eq 766 (Maynard.ScaledStep.good 766 848 j)
      (Maynard.ScaledStep.measurable_good 766 848 j)
    change (Measure.pi (fun _ : Fin 766 => law)).real (Maynard.ScaledStep.good 766 848 j) =
      (320 / 127 : ℝ) ^ 766 * z at heq
    rw [← heq]
    exact good_probability_lower j
  have hcancel : (127 / 320 : ℝ) ^ 766 * (320 / 127 : ℝ) ^ 766 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    probabilityLower j * (127 / 320 : ℝ) ^ 766 ≤
        (127 / 320 : ℝ) ^ 766 * ((320 / 127 : ℝ) ^ 766 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 766 by positivity)
      simpa only [mul_comm (probabilityLower j)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

/-- Certified lower bound for the unscaled first-slice mass. -/
theorem sliceMass_lower :
    (4388501 / 2500000 : ℝ) * (127 / 320 : ℝ) ^ 766 ≤
      Maynard.ScaledStep.sliceMass 766 848 := by
  have hnum : (∑ j : Fin 7, layerWeight j * probabilityLower j) =
      (4388501 / 2500000 : ℝ) := by
    norm_num [Fin.sum_univ_succ, layerWeight, probabilityLower]
  calc
    (4388501 / 2500000 : ℝ) * (127 / 320 : ℝ) ^ 766 =
        (∑ j : Fin 7, layerWeight j * probabilityLower j) *
          (127 / 320 : ℝ) ^ 766 := by rw [hnum]
    _ = ∑ j : Fin 7, layerWeight j *
          (probabilityLower j * (127 / 320 : ℝ) ^ 766) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_assoc _ _ _
    _ ≤ ∑ j : Fin 7, layerWeight j *
        ∫ x in Maynard.ScaledStep.good 766 848 j, productSq 766 x := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (good_product_integral_lower j) (layerWeight_nonneg j)
    _ ≤ Maynard.ScaledStep.sliceMass 766 848 := weighted_layers_le_sliceMass 766 848

/-- Exact arithmetic margin after accounting for the factor `767/848` from
rescaling the 767-coordinate simplex. -/
theorem numerical_margin :
    (127 / 320 : ℝ) <
      ((1 / 4 : ℝ) - 1 / 50000) * (767 / 848) * (4388501 / 2500000) := by
  norm_num

/-- The corresponding certified score lower bound is greater than the
strict detector threshold. -/
theorem numerical_score :
    (1 / ((1 / 4 : ℝ) - 1 / 50000)) < (3365980267 / 841375000 : ℝ) ∧
      (3365980267 / 841375000 : ℝ) =
        (767 / 848) * (4388501 / 2500000) / (127 / 320) := by
  norm_num

#print axioms good_probability_lower
#print axioms sliceMass_lower
#print axioms numerical_margin
#print axioms numerical_score

end Maynard.ScaledLayerCertificate
