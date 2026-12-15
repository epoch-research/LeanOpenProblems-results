import Submission.GPY.VaughanParameters

/-!
# Optimizing the long Vaughan block expressions

For `U = V = floor(T^(1/6))`, the two previously verified dyadic means are
bounded by a common expression `T + Q²√T + Q T^(11/12)`.  This explicit
power saving is enough for the fixed-power-level BV reduction.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 2000000

namespace GPY.VaughanShapeBounds

open GPY.VaughanLongMean GPY.VaughanParameters GPY.VaughanReduction

/-- The useful part of the relaxed Vaughan shape. -/
noncomputable def reducedShape (T Q : ℕ) : ℝ :=
  (T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) +
    (Q : ℝ) * (T : ℝ) ^ (11 / 12 : ℝ)

theorem reducedShape_nonneg (T Q : ℕ) : 0 ≤ reducedShape T Q := by
  unfold reducedShape
  positivity

theorem reducedShape_le_vaughanShape (T Q : ℕ) : reducedShape T Q ≤ vaughanShape T Q := by
  unfold reducedShape vaughanShape
  have hextra : 0 ≤ (T : ℝ) ^ (3 / 4 : ℝ) * (Q : ℝ) * Real.sqrt (Q : ℝ) := by positivity
  linarith

/-- Cross-term simplification for the long third Vaughan piece. -/
theorem longTypeI_shape_le (T Q : ℕ) (hT : 1 ≤ T) :
    longBlockShape T Q (sixthRootCutoff T)
        (sixthRootCutoff T * sixthRootCutoff T) ≤ 5 * reducedShape T Q := by
  let U := sixthRootCutoff T
  let P : ℝ := (T : ℝ) ^ (11 / 12 : ℝ)
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hP0 : 0 ≤ P := Real.rpow_nonneg hT0 _
  have hroot : Real.sqrt (((U * U : ℕ) : ℝ)) = (U : ℝ) := by
    rw [Nat.cast_mul, ← pow_two, Real.sqrt_sq hU0]
  have hcross : (Q : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (((U * U : ℕ) : ℝ))) ≤
      (Q : ℝ) * P := by
    rw [hroot]
    exact mul_le_mul_of_nonneg_left (sqrtT_mul_cutoff_le T hT) hQ0
  have hdiv := div_sqrt_sixthRootCutoff_le T hT
  have hdivmul := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 2 * (Q : ℝ) by positivity)
  have hdenom : 2 * (Q : ℝ) * (T : ℝ) / Real.sqrt (U : ℝ) ≤ 4 * ((Q : ℝ) * P) := by
    calc
      _ = (2 * (Q : ℝ)) * ((T : ℝ) / Real.sqrt (U : ℝ)) := by ring
      _ ≤ (2 * (Q : ℝ)) * (2 * P) := hdivmul
      _ = _ := by ring
  change (T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) +
    (Q : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (((U * U : ℕ) : ℝ))) +
    2 * (Q : ℝ) * (T : ℝ) / Real.sqrt (U : ℝ) ≤
      5 * ((T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) + (Q : ℝ) * P)
  have hb : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by positivity
  linarith

/-- Cross-term simplification for the long fourth Vaughan piece. -/
theorem term4_shape_le (T Q : ℕ) (hT : 1 ≤ T) :
    longBlockShape T Q (sixthRootCutoff T) (T / (sixthRootCutoff T + 1)) ≤
      6 * reducedShape T Q := by
  let U := sixthRootCutoff T
  let P : ℝ := (T : ℝ) ^ (11 / 12 : ℝ)
  have hU : 0 < U := by have := (sixthRootCutoff_bounds T hT).1; omega
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hP0 : 0 ≤ P := Real.rpow_nonneg hT0 _
  have hcross0 := (sqrtT_mul_sqrt_div_le T U hU).trans (div_sqrt_sixthRootCutoff_le T hT)
  have hcross : (Q : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (((T / (U + 1) : ℕ) : ℝ))) ≤
      2 * ((Q : ℝ) * P) := by
    calc
      _ ≤ (Q : ℝ) * (2 * P) := mul_le_mul_of_nonneg_left hcross0 hQ0
      _ = _ := by ring
  have hdiv := div_sqrt_sixthRootCutoff_le T hT
  have hdenom : 2 * (Q : ℝ) * (T : ℝ) / Real.sqrt (U : ℝ) ≤ 4 * ((Q : ℝ) * P) := by
    calc
      _ = (2 * (Q : ℝ)) * ((T : ℝ) / Real.sqrt (U : ℝ)) := by ring
      _ ≤ (2 * (Q : ℝ)) * (2 * P) :=
        mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = _ := by ring
  change (T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) +
    (Q : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt (((T / (U + 1) : ℕ) : ℝ))) +
    2 * (Q : ℝ) * (T : ℝ) / Real.sqrt (U : ℝ) ≤
      6 * ((T : ℝ) + (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) + (Q : ℝ) * P)
  have hb : 0 ≤ (Q : ℝ) ^ 2 * Real.sqrt (T : ℝ) := by positivity
  linarith

#print axioms reducedShape_le_vaughanShape
#print axioms longTypeI_shape_le
#print axioms term4_shape_le

end GPY.VaughanShapeBounds
