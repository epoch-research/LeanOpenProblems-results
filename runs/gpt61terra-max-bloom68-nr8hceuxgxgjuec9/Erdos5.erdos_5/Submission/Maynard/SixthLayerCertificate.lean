import Submission.Maynard.HigherProfile
import Submission.Maynard.ShiftedSixthConcentration
import Submission.Maynard.ScaledStep

/-!
# A 395-dimensional sixth-moment certificate

The exact centered moments and independent shifted sixth-moment concentration
give seven rational slice-probability bounds.  With 394 outer coordinates and
unscaled cutoff 465 their weighted sum certifies a simplex score strictly
above the Maynard detector threshold.  Smoothing is proved separately.
-/

open Filter Finset Set MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.SixthLayerCertificate

open Maynard.VariationalStep Maynard.ProfileMeasure Maynard.FourthProfile Maynard.ThirdProfile
open Maynard.HigherProfile Maynard.FourthMoment Maynard.ShiftedSixthConcentration
open Maynard.ProductDensity Maynard.SimplexTest Maynard.LayeredWitness Maynard.ScaledStep

/-- Rational lower bounds on the seven layer-completion probabilities. -/
noncomputable def probabilityLower (j : Fin 7) : ℝ :=
  ![(973802 / 1000000 : ℝ), 973357 / 1000000, 972440 / 1000000,
    970495 / 1000000, 966147 / 1000000, 955244 / 1000000, 921401 / 1000000] j

/-- Each layer may use its own nonnegative shift in Markov's inequality. -/
noncomputable def layerShift (j : Fin 7) : ℝ :=
  ![(16 : ℝ), 16, 16, 17, 18, 23, 37] j

theorem good_probability_lower (j : Fin 7) :
    probabilityLower j ≤ (Measure.pi (fun _ : Fin 394 => law)).real
      (Maynard.ScaledStep.good 394 465 j) := by
  let a : ℝ := (465 : ℝ) - upper j - (394 : ℝ) * (109 / 127)
  have ha : 0 < a := by
    dsimp [a]
    fin_cases j <;> norm_num [upper]
  have ht : 0 ≤ layerShift j := by fin_cases j <;> norm_num [layerShift]
  have h := product_good_probability_shifted_sixth law
    (fun t : ℝ => t - (109 / 127 : ℝ)) centered_memLp_top law_centered_mean
      a (layerShift j) ha ht 394
  have heq : {x : Fin 394 → ℝ |
      coordSum (fun t : ℝ => t - (109 / 127 : ℝ)) 394 x ≤ a} =
      Maynard.ScaledStep.good 394 465 j := by
    ext x
    change (∑ i : Fin 394, (x i - (109 / 127 : ℝ))) ≤ a ↔
      (∑ i : Fin 394, x i) ≤ (465 : ℝ) - upper j
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [a]
    constructor <;> intro hx <;> linarith
  rw [heq] at h
  have hnum : probabilityLower j ≤
      1 - shiftedSixthFormula law (fun t : ℝ => t - (109 / 127 : ℝ)) 394
        (layerShift j) /
          ((465 : ℝ) - upper j - (394 : ℝ) * (109 / 127) + layerShift j) ^ 6 := by
    rw [shiftedSixthFormula, law_centered_sixth, law_centered_fifth,
      law_centered_fourth, law_centered_third, law_centered_second]
    fin_cases j <;> norm_num [probabilityLower, upper, layerShift]
  exact hnum.trans h

theorem good_product_integral_lower (j : Fin 7) :
    probabilityLower j * (127 / 320 : ℝ) ^ 394 ≤
      ∫ x in Maynard.ScaledStep.good 394 465 j, productSq 394 x := by
  let z : ℝ := ∫ x in Maynard.ScaledStep.good 394 465 j, productSq 394 x
  have hprob : probabilityLower j ≤ (320 / 127 : ℝ) ^ 394 * z := by
    have heq := product_law_real_eq 394 (Maynard.ScaledStep.good 394 465 j)
      (Maynard.ScaledStep.measurable_good 394 465 j)
    change (Measure.pi (fun _ : Fin 394 => law)).real (Maynard.ScaledStep.good 394 465 j) =
      (320 / 127 : ℝ) ^ 394 * z at heq
    rw [← heq]
    exact good_probability_lower j
  have hcancel : (127 / 320 : ℝ) ^ 394 * (320 / 127 : ℝ) ^ 394 = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    probabilityLower j * (127 / 320 : ℝ) ^ 394 ≤
        (127 / 320 : ℝ) ^ 394 * ((320 / 127 : ℝ) ^ 394 * z) := by
      have h := mul_le_mul_of_nonneg_left hprob
        (show 0 ≤ (127 / 320 : ℝ) ^ 394 by positivity)
      simpa only [mul_comm (probabilityLower j)] using h
    _ = z := by rw [← mul_assoc, hcancel, one_mul]

/-- The certified unscaled slice-mass lower bound. -/
theorem sliceMass_lower :
    (23365379 / 12500000 : ℝ) * (127 / 320 : ℝ) ^ 394 ≤
      Maynard.ScaledStep.sliceMass 394 465 := by
  have hnum : (∑ j : Fin 7, layerWeight j * probabilityLower j) =
      (23365379 / 12500000 : ℝ) := by
    norm_num [Fin.sum_univ_succ, layerWeight, probabilityLower]
  calc
    (23365379 / 12500000 : ℝ) * (127 / 320 : ℝ) ^ 394 =
        (∑ j : Fin 7, layerWeight j * probabilityLower j) *
          (127 / 320 : ℝ) ^ 394 := by rw [hnum]
    _ = ∑ j : Fin 7, layerWeight j *
          (probabilityLower j * (127 / 320 : ℝ) ^ 394) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_assoc _ _ _
    _ ≤ ∑ j : Fin 7, layerWeight j *
        ∫ x in Maynard.ScaledStep.good 394 465 j, productSq 394 x := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (good_product_integral_lower j) (layerWeight_nonneg j)
    _ ≤ Maynard.ScaledStep.sliceMass 394 465 := weighted_layers_le_sliceMass 394 465

/-- Strict margin after the `395/465` change-of-variables factor. -/
theorem numerical_margin :
    (127 / 320 : ℝ) <
      ((1 / 4 : ℝ) - 1 / 1000000) * (395 / 465) * (23365379 / 12500000) := by
  norm_num

/-- The certified score lower bound lies above the detector threshold. -/
theorem numerical_score :
    (1 / ((1 / 4 : ℝ) - 1 / 1000000)) < (3691729882 / 922734375 : ℝ) ∧
      (3691729882 / 922734375 : ℝ) =
        (395 / 465) * (23365379 / 12500000) / (127 / 320) := by
  norm_num

#print axioms good_probability_lower
#print axioms sliceMass_lower
#print axioms numerical_score

end Maynard.SixthLayerCertificate
