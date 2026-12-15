import Submission.Maynard.ShiftedLayerCertificate
import Submission.Maynard.ScaledSimplex

/-!
# A certified 422-dimensional simplex score

The shifted fourth-moment slice certificate, exact scaling, and positive mass give
a step-profile score above the strict Maynard detector threshold.
-/

open Filter Finset Set MeasureTheory
open scoped Topology BigOperators ENNReal

set_option maxRecDepth 32768
set_option maxHeartbeats 0

namespace Maynard.ShiftedSimplex

open Maynard.SimplexScale Maynard.PiecewiseTest Maynard.ScaledSimplex
open Maynard.ShiftedLayerCertificate

/-- The 422-dimensional step profile has strictly positive unit mass. -/
theorem step_mass_pos : 0 < unitMass 422 (F 422 488) := by
  rw [show unitMass 422 (F 422 488) = ((488 : ℝ) ^ 422)⁻¹ *
      Maynard.ScaledStep.mass 422 488 from unitMass_eq 421 488 (by norm_num)]
  exact mul_pos (by positivity) (Maynard.ScaledStep.mass_pos 422 488 (by norm_num))

/-- Certified score of the step profile before smoothing. -/
theorem step_score_lower :
    (9683933409 / 2420937500 : ℝ) ≤
      (∑ i : Fin 422, unitSliceJ 421 (F 422 488) i) / unitMass 422 (F 422 488) := by
  apply (le_div_iff₀ step_mass_pos).2
  let B : ℝ := (127 / 320 : ℝ) ^ 421
  have hp : (127 / 320 : ℝ) ^ 422 = (127 / 320 : ℝ) * B := by
    dsimp [B]
    change (127 / 320 : ℝ) ^ (421 + 1) = _
    rw [pow_succ, mul_comm]
  have hr : 0 ≤ (9683933409 / 2420937500 : ℝ) := by norm_num
  have hf : 0 ≤ (422 / 488 : ℝ) := by norm_num
  have hnum : (9683933409 / 2420937500 : ℝ) * (127 / 320) =
      (422 / 488) * (45895419 / 25000000) := by norm_num
  have hraw : (9683933409 / 2420937500 : ℝ) * Maynard.ScaledStep.mass 422 488 ≤
      (422 / 488 : ℝ) * Maynard.ScaledStep.sliceMass 421 488 := by
    calc
      _ ≤ (9683933409 / 2420937500 : ℝ) * (127 / 320 : ℝ) ^ 422 :=
        mul_le_mul_of_nonneg_left (Maynard.ScaledStep.mass_le 422 488) hr
      _ = (422 / 488 : ℝ) * ((45895419 / 25000000 : ℝ) * B) := by
        rw [hp, ← mul_assoc, hnum, mul_assoc]
      _ ≤ (422 / 488 : ℝ) * Maynard.ScaledStep.sliceMass 421 488 :=
        mul_le_mul_of_nonneg_left sliceMass_lower hf
  have hc : 0 ≤ ((488 : ℝ) ^ 422)⁻¹ := by positivity
  rw [show unitMass 422 (F 422 488) = ((488 : ℝ) ^ 422)⁻¹ *
      Maynard.ScaledStep.mass 422 488 from unitMass_eq 421 488 (by norm_num)]
  rw [show (∑ i : Fin 422, unitSliceJ 421 (F 422 488) i) =
      (422 / 488 : ℝ) * ((488 : ℝ) ^ 422)⁻¹ *
        Maynard.ScaledStep.sliceMass 421 488 from unitSlice_sum_eq 421 488 (by norm_num)]
  calc
    (9683933409 / 2420937500 : ℝ) *
        (((488 : ℝ) ^ 422)⁻¹ * Maynard.ScaledStep.mass 422 488) =
        ((488 : ℝ) ^ 422)⁻¹ *
          ((9683933409 / 2420937500 : ℝ) * Maynard.ScaledStep.mass 422 488) := by
      exact mul_left_comm _ _ _
    _ ≤ ((488 : ℝ) ^ 422)⁻¹ *
        ((422 / 488 : ℝ) * Maynard.ScaledStep.sliceMass 421 488) :=
      mul_le_mul_of_nonneg_left hraw hc
    _ = (422 / 488 : ℝ) * ((488 : ℝ) ^ 422)⁻¹ *
        Maynard.ScaledStep.sliceMass 421 488 := by
      exact (mul_left_comm ((488 : ℝ) ^ 422)⁻¹ (422 / 488 : ℝ) _).trans
        (mul_assoc (422 / 488 : ℝ) ((488 : ℝ) ^ 422)⁻¹ _).symm

/-- Strict detector inequality before smoothing. -/
theorem step_detector_margin :
    unitMass 422 (F 422 488) < ((1 / 4 : ℝ) - 1 / 1000000) *
      ∑ i : Fin 422, unitSliceJ 421 (F 422 488) i := by
  let d : ℝ := (1 / 4 : ℝ) - 1 / 1000000
  have hd : 0 < d := by dsimp [d]; norm_num
  have hs : 1 / d <
      (∑ i : Fin 422, unitSliceJ 421 (F 422 488) i) / unitMass 422 (F 422 488) :=
    numerical_score.1.trans_le step_score_lower
  have hs' := (lt_div_iff₀ step_mass_pos).mp hs
  have hmul := mul_lt_mul_of_pos_left hs' hd
  have heq : d * (1 / d * unitMass 422 (F 422 488)) = unitMass 422 (F 422 488) := by
    field_simp
  change unitMass 422 (F 422 488) < d *
    (∑ i : Fin 422, unitSliceJ 421 (F 422 488) i)
  rwa [heq] at hmul

#print axioms step_mass_pos
#print axioms step_score_lower
#print axioms step_detector_margin

end Maynard.ShiftedSimplex
