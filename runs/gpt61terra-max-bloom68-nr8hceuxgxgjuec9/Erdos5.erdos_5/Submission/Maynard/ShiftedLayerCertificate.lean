import Submission.Maynard.ThirdProfile
import Submission.Maynard.ShiftedFourthConcentration
import Submission.Maynard.ScaledStep

/-!
# A 422-dimensional fourth-moment certificate

The exact third and fourth central moments of the seven-step profile and independent
shifted fourth-moment concentration give seven rational slice-probability bounds.
With 421 outer coordinates and unscaled cutoff 488, their weighted sum
certifies a simplex score strictly above the Maynard detector threshold.
The passage to the unit simplex and smoothing are proved separately.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ShiftedLayerCertificate

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.FourthProfile Maynard.ThirdProfile
open Maynard.FourthMoment Maynard.ShiftedFourthConcentration Maynard.ProductDensity
open Maynard.SimplexTest Maynard.LayeredWitness Maynard.ScaledStep

/-- Rational lower bounds on the seven layer-completion probabilities. -/
noncomputable def probabilityLower (j : Fin 7) : ℝ :=
  ![(956385 / 1000000 : ℝ), 955889 / 1000000, 954874 / 1000000,
    952763 / 1000000, 948175 / 1000000, 937315 / 1000000, 906432 / 1000000] j

/-- Each layer may use its own nonnegative shift in Markov's inequality. -/
noncomputable def layerShift (j : Fin 7) : ℝ :=
  ![(15 : ℝ), 15, 15, 16, 16, 18, 23] j

theorem good_probability_lower (j : Fin 7) :
    probabilityLower j ≤ (Measure.pi (fun _ : Fin 421 => law)).real
      (Maynard.ScaledStep.good 421 488 j) := by
  let a : ℝ := (488 : ℝ) - upper j - (421 : ℝ) * (109 / 127)
  have ha : 0 < a := by
    dsimp [a]
    fin_cases j <;> norm_num [upper]
  have ht : 0 ≤ layerShift j := by fin_cases j <;> norm_num [layerShift]
  have h := product_good_probability_shifted_fourth law
    (fun t : ℝ => t - (109 / 127 : ℝ)) centered_memLp_top law_centered_mean
      a (layerShift j) ha ht 421
  have heq : {x : Fin 421 → ℝ |
      coordSum (fun t : ℝ => t - (109 / 127 : ℝ)) 421 x ≤ a} =
      Maynard.ScaledStep.good 421 488 j := by
    ext x
    change (∑ i : Fin 421, (x i - (109 / 127 : ℝ))) ≤ a ↔
      (∑ i : Fin 421, x i) ≤ (488 : ℝ) - upper j
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [a]
    constructor <;> intro hx <;> linarith
  rw [law_centered_fourth, law_centered_third, law_centered_second, heq] at h
  have hnum : probabilityLower j ≤
      1 - ((421 : ℝ) * (963002755011136 / 812952003125) +
        3 * (421 : ℝ) * ((421 : ℝ) - 1) * (1174208 / 241935) ^ 2 +
        4 * layerShift j * (421 : ℝ) * (16890509232 / 256047875) +
        6 * (layerShift j) ^ 2 * (421 : ℝ) * (1174208 / 241935) +
        (layerShift j) ^ 4) /
          ((488 : ℝ) - upper j - (421 : ℝ) * (109 / 127) + layerShift j) ^ 4 := by
    fin_cases j <;> norm_num [probabilityLower, upper, layerShift]
  exact hnum.trans h

theorem good_product_integral_lower (j : Fin 7) :
    probabilityLower j * (127 / 320 : ℝ) ^ 421 ≤
      ∫ x in Maynard.ScaledStep.good 421 488 j, productSq 421 x := by
  let z : ℝ := ∫ x in Maynard.ScaledStep.good 421 488 j, productSq 421 x
  have hprob : probabilityLower j ≤ (320 / 127 : ℝ) ^ 421 * z := by
    have heq := product_law_real_eq 421 (Maynard.ScaledStep.good 421 488 j)
      (Maynard.ScaledStep.measurable_good 421 488 j)
    change (Measure.pi (fun _ : Fin 421 => law)).real (Maynard.ScaledStep.good 421 488 j) =
      (320 / 127 : ℝ) ^ 421 * z at heq
    rw [← heq]
    exact good_probability_lower j
  have hcancel : (127 / 320 : ℝ) ^ 421 * (320 / 127 : ℝ) ^ 421 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    probabilityLower j * (127 / 320 : ℝ) ^ 421 ≤
        (127 / 320 : ℝ) ^ 421 * ((320 / 127 : ℝ) ^ 421 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 421 by positivity)
      simpa only [mul_comm (probabilityLower j)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

/-- The certified unscaled slice-mass lower bound. -/
theorem sliceMass_lower :
    (45895419 / 25000000 : ℝ) * (127 / 320 : ℝ) ^ 421 ≤
      Maynard.ScaledStep.sliceMass 421 488 := by
  have hnum : (∑ j : Fin 7, layerWeight j * probabilityLower j) =
      (45895419 / 25000000 : ℝ) := by
    norm_num [Fin.sum_univ_succ, layerWeight, probabilityLower]
  calc
    (45895419 / 25000000 : ℝ) * (127 / 320 : ℝ) ^ 421 =
        (∑ j : Fin 7, layerWeight j * probabilityLower j) *
          (127 / 320 : ℝ) ^ 421 := by rw [hnum]
    _ = ∑ j : Fin 7, layerWeight j *
          (probabilityLower j * (127 / 320 : ℝ) ^ 421) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_assoc _ _ _
    _ ≤ ∑ j : Fin 7, layerWeight j *
        ∫ x in Maynard.ScaledStep.good 421 488 j, productSq 421 x := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (good_product_integral_lower j) (layerWeight_nonneg j)
    _ ≤ Maynard.ScaledStep.sliceMass 421 488 := weighted_layers_le_sliceMass 421 488

/-- Strict margin after the `422/488` change-of-variables factor. -/
theorem numerical_margin :
    (127 / 320 : ℝ) <
      ((1 / 4 : ℝ) - 1 / 1000000) * (422 / 488) * (45895419 / 25000000) := by
  norm_num

/-- The certified score lower bound lies above the detector threshold. -/
theorem numerical_score :
    (1 / ((1 / 4 : ℝ) - 1 / 1000000)) < (9683933409 / 2420937500 : ℝ) ∧
      (9683933409 / 2420937500 : ℝ) =
        (422 / 488) * (45895419 / 25000000) / (127 / 320) := by
  norm_num

#print axioms good_probability_lower
#print axioms sliceMass_lower
#print axioms numerical_score

end Maynard.ShiftedLayerCertificate
