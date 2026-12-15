import Submission.Maynard.SixthLayerCertificate
import Submission.Maynard.ScaledSimplex

/-!
# A certified 395-dimensional simplex score

The shifted sixth-moment slice certificate, exact scaling, and positive mass give
a step-profile score above the strict Maynard detector threshold.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.SixthSimplex

open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.ScaledSimplex
open Maynard.SixthLayerCertificate

/-- The 395-dimensional step profile has strictly positive unit mass. -/
theorem step_mass_pos : 0 < unitMass 395 (F 395 465) := by
  rw [show unitMass 395 (F 395 465) = ((465 : ℝ) ^ 395)⁻¹ *
      Maynard.ScaledStep.mass 395 465 from unitMass_eq 394 465 (by norm_num)]
  exact mul_pos (by positivity) (Maynard.ScaledStep.mass_pos 395 465 (by norm_num))

/-- Certified score of the step profile before smoothing. -/
theorem step_score_lower :
    (3691729882 / 922734375 : ℝ) ≤
      (∑ i : Fin 395, unitSliceJ 394 (F 395 465) i) / unitMass 395 (F 395 465) := by
  apply (le_div_iff₀ step_mass_pos).2
  let B : ℝ := (127 / 320 : ℝ) ^ 394
  have hp : (127 / 320 : ℝ) ^ 395 = (127 / 320 : ℝ) * B := by
    dsimp [B]
    change (127 / 320 : ℝ) ^ (394 + 1) = _
    rw [pow_succ, mul_comm]
  have hr : 0 ≤ (3691729882 / 922734375 : ℝ) := by norm_num
  have hf : 0 ≤ (395 / 465 : ℝ) := by norm_num
  have hnum : (3691729882 / 922734375 : ℝ) * (127 / 320) =
      (395 / 465) * (23365379 / 12500000) := by norm_num
  have hraw : (3691729882 / 922734375 : ℝ) * Maynard.ScaledStep.mass 395 465 ≤
      (395 / 465 : ℝ) * Maynard.ScaledStep.sliceMass 394 465 := by
    calc
      _ ≤ (3691729882 / 922734375 : ℝ) * (127 / 320 : ℝ) ^ 395 :=
        mul_le_mul_of_nonneg_left (Maynard.ScaledStep.mass_le 395 465) hr
      _ = (395 / 465 : ℝ) * ((23365379 / 12500000 : ℝ) * B) := by
        rw [hp, ← mul_assoc, hnum, mul_assoc]
      _ ≤ (395 / 465 : ℝ) * Maynard.ScaledStep.sliceMass 394 465 :=
        mul_le_mul_of_nonneg_left sliceMass_lower hf
  have hc : 0 ≤ ((465 : ℝ) ^ 395)⁻¹ := by positivity
  rw [show unitMass 395 (F 395 465) = ((465 : ℝ) ^ 395)⁻¹ *
      Maynard.ScaledStep.mass 395 465 from unitMass_eq 394 465 (by norm_num)]
  rw [show (∑ i : Fin 395, unitSliceJ 394 (F 395 465) i) =
      (395 / 465 : ℝ) * ((465 : ℝ) ^ 395)⁻¹ *
        Maynard.ScaledStep.sliceMass 394 465 from unitSlice_sum_eq 394 465 (by norm_num)]
  calc
    (3691729882 / 922734375 : ℝ) *
        (((465 : ℝ) ^ 395)⁻¹ * Maynard.ScaledStep.mass 395 465) =
        ((465 : ℝ) ^ 395)⁻¹ *
          ((3691729882 / 922734375 : ℝ) * Maynard.ScaledStep.mass 395 465) := by
      exact mul_left_comm _ _ _
    _ ≤ ((465 : ℝ) ^ 395)⁻¹ *
        ((395 / 465 : ℝ) * Maynard.ScaledStep.sliceMass 394 465) :=
      mul_le_mul_of_nonneg_left hraw hc
    _ = (395 / 465 : ℝ) * ((465 : ℝ) ^ 395)⁻¹ *
        Maynard.ScaledStep.sliceMass 394 465 := by
      exact (mul_left_comm ((465 : ℝ) ^ 395)⁻¹ (395 / 465 : ℝ) _).trans
        (mul_assoc (395 / 465 : ℝ) ((465 : ℝ) ^ 395)⁻¹ _).symm

/-- Strict detector inequality before smoothing. -/
theorem step_detector_margin :
    unitMass 395 (F 395 465) < ((1 / 4 : ℝ) - 1 / 1000000) *
      ∑ i : Fin 395, unitSliceJ 394 (F 395 465) i := by
  let d : ℝ := (1 / 4 : ℝ) - 1 / 1000000
  have hd : 0 < d := by dsimp [d]; norm_num
  have hs : 1 / d <
      (∑ i : Fin 395, unitSliceJ 394 (F 395 465) i) / unitMass 395 (F 395 465) :=
    numerical_score.1.trans_le step_score_lower
  have hs' := (lt_div_iff₀ step_mass_pos).mp hs
  have hmul := mul_lt_mul_of_pos_left hs' hd
  have heq : d * (1 / d * unitMass 395 (F 395 465)) = unitMass 395 (F 395 465) := by
    field_simp
  change unitMass 395 (F 395 465) < d *
    (∑ i : Fin 395, unitSliceJ 394 (F 395 465) i)
  rwa [heq] at hmul

#print axioms step_mass_pos
#print axioms step_score_lower
#print axioms step_detector_margin

end Maynard.SixthSimplex
