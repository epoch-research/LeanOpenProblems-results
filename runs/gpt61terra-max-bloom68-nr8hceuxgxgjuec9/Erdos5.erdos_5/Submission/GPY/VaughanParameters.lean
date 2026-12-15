import Submission.GPY.VaughanLongMean

/-!
# A fixed sixth-root choice of Vaughan parameters

The parameter choice `U = V = floor(T^(1/6))` is deliberately weaker than
the optimized classical choice but suffices for every fixed distribution
level below one half.  The inequalities in this file are elementary and
independent of the distribution of primes.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 2000000

namespace GPY.VaughanParameters

/-- A simple, modulus-independent choice for the two Vaughan cutoffs. -/
noncomputable def sixthRootCutoff (T : ℕ) : ℕ := ⌊(T : ℝ) ^ (1 / 6 : ℝ)⌋₊

/-- The cutoff is positive and lies between half and all of the real sixth
root. -/
theorem sixthRootCutoff_bounds (T : ℕ) (hT : 1 ≤ T) :
    1 ≤ sixthRootCutoff T ∧
      (sixthRootCutoff T : ℝ) ≤ (T : ℝ) ^ (1 / 6 : ℝ) ∧
      (T : ℝ) ^ (1 / 6 : ℝ) ≤ 2 * (sixthRootCutoff T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hx1 : (1 : ℝ) ≤ (T : ℝ) ^ (1 / 6 : ℝ) :=
    Real.one_le_rpow hT1 (by norm_num)
  have hU : 1 ≤ sixthRootCutoff T := by
    unfold sixthRootCutoff
    exact Nat.le_floor (by simpa using hx1)
  have hUreal : (1 : ℝ) ≤ sixthRootCutoff T := by exact_mod_cast hU
  have hfloor : (sixthRootCutoff T : ℝ) ≤ (T : ℝ) ^ (1 / 6 : ℝ) := by
    unfold sixthRootCutoff
    exact Nat.floor_le (Real.rpow_nonneg hT0 _)
  have hupper : (T : ℝ) ^ (1 / 6 : ℝ) < (sixthRootCutoff T : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  exact ⟨hU, hfloor, by linarith⟩

theorem sixthRootCutoff_le_quarter (T : ℕ) (hT : 1 ≤ T) :
    (sixthRootCutoff T : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  exact (sixthRootCutoff_bounds T hT).2.1 |>.trans
    (Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num : (1 / 6 : ℝ) ≤ 1 / 4))

theorem sixthRootCutoff_le_sqrt (T : ℕ) (hT : 1 ≤ T) :
    (sixthRootCutoff T : ℝ) ≤ Real.sqrt (T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  calc
    _ ≤ (T : ℝ) ^ (1 / 4 : ℝ) := sixthRootCutoff_le_quarter T hT
    _ ≤ (T : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)
    _ = _ := (Real.sqrt_eq_rpow _).symm

/-- A floored sixth root is large enough to save a twelfth power in the
Type-II denominator. -/
theorem div_sqrt_sixthRootCutoff_le (T : ℕ) (hT : 1 ≤ T) :
    (T : ℝ) / Real.sqrt (sixthRootCutoff T : ℝ) ≤
      2 * (T : ℝ) ^ (11 / 12 : ℝ) := by
  let U := sixthRootCutoff T
  let r : ℝ := (T : ℝ) ^ (1 / 12 : ℝ)
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hU : 1 ≤ U := (sixthRootCutoff_bounds T hT).1
  have hUp : (0 : ℝ) < U := by exact_mod_cast (show 0 < U by omega)
  have hsU : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hUp
  have hr0 : 0 ≤ r := Real.rpow_nonneg hT0 _
  have hr2 : r ^ 2 = (T : ℝ) ^ (1 / 6 : ℝ) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
    norm_num
  have hfloor : (T : ℝ) ^ (1 / 6 : ℝ) ≤ 2 * (U : ℝ) :=
    (sixthRootCutoff_bounds T hT).2.2
  have hrsq : r ≤ 2 * Real.sqrt (U : ℝ) := by
    have hroot0 := Real.sqrt_nonneg (U : ℝ)
    have hroot2 := Real.sq_sqrt hUp.le
    nlinarith [sq_nonneg (r + 2 * Real.sqrt (U : ℝ))]
  have hprod : (T : ℝ) ^ (11 / 12 : ℝ) * r = T := by
    dsimp [r]
    rw [← Real.rpow_add hTp]
    norm_num
  have hp0 : 0 ≤ (T : ℝ) ^ (11 / 12 : ℝ) := Real.rpow_nonneg hT0 _
  have hmul := mul_le_mul_of_nonneg_left hrsq hp0
  apply (div_le_iff₀ hsU).2
  nlinarith

/-- In the range `Q² ≤ T`, the short Pólya–Vinogradov factor is absorbed by
`√T`. -/
theorem cutoff_mul_sqrtQ_le_sqrtT (T Q : ℕ) (hT : 1 ≤ T) (hQsq : Q ^ 2 ≤ T) :
    (sixthRootCutoff T : ℝ) * Real.sqrt (Q : ℝ) ≤ Real.sqrt (T : ℝ) := by
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hq2 : (Q : ℝ) ^ 2 ≤ T := by exact_mod_cast hQsq
  have hQsqrt : (Q : ℝ) ≤ Real.sqrt (T : ℝ) := (Real.le_sqrt hQ0 hT0).2 hq2
  have hquarter0 : 0 ≤ (T : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hT0 _
  have hsqrtsqrt : Real.sqrt (Real.sqrt (T : ℝ)) = (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hT0]
    norm_num
  have hQs : Real.sqrt (Q : ℝ) ≤ (T : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← hsqrtsqrt]
    exact Real.sqrt_le_sqrt hQsqrt
  have hU := sixthRootCutoff_le_quarter T hT
  have hprod := mul_le_mul hU hQs (Real.sqrt_nonneg _) hquarter0
  have hquarter_sq : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (T : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0, Real.sqrt_eq_rpow]
    norm_num
  have heq : (T : ℝ) ^ (1 / 4 : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (T : ℝ) := by
    simpa only [pow_two] using hquarter_sq
  exact hprod.trans_eq heq

/-- The cross term from the long third Vaughan piece is dominated by the
`T^(11/12)` term. -/
theorem sqrtT_mul_cutoff_le (T : ℕ) (hT : 1 ≤ T) :
    Real.sqrt (T : ℝ) * (sixthRootCutoff T : ℝ) ≤ (T : ℝ) ^ (11 / 12 : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTp : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hU := sixthRootCutoff_le_quarter T hT
  calc
    _ ≤ Real.sqrt (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg _)
    _ = (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hTp]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT1 (by norm_num)

/-- The cross term from the long fourth piece is at most `T/√U`. -/
theorem sqrtT_mul_sqrt_div_le (T U : ℕ) (hU : 0 < U) :
    Real.sqrt (T : ℝ) * Real.sqrt (((T / (U + 1) : ℕ) : ℝ)) ≤
      (T : ℝ) / Real.sqrt (U : ℝ) := by
  let D := T / (U + 1)
  have hU0 : (0 : ℝ) ≤ U := Nat.cast_nonneg U
  have hUp : (0 : ℝ) < U := by exact_mod_cast hU
  have hUp' : 0 < Real.sqrt (U : ℝ) := Real.sqrt_pos.mpr hUp
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hDU : D * U ≤ T := by
    have hdiv : D * (U + 1) ≤ T := Nat.div_mul_le_self T (U + 1)
    nlinarith
  have hDUr : (D : ℝ) * (U : ℝ) ≤ T := by exact_mod_cast hDU
  have hroot : Real.sqrt (D : ℝ) * Real.sqrt (U : ℝ) ≤ Real.sqrt (T : ℝ) := by
    rw [← Real.sqrt_mul hD0]
    exact Real.sqrt_le_sqrt hDUr
  apply (le_div_iff₀ hUp').2
  calc
    _ = Real.sqrt (T : ℝ) * (Real.sqrt (D : ℝ) * Real.sqrt (U : ℝ)) := by ring
    _ ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
      mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hT0

#print axioms sixthRootCutoff_bounds
#print axioms div_sqrt_sixthRootCutoff_le
#print axioms cutoff_mul_sqrtQ_le_sqrtT
#print axioms sqrtT_mul_cutoff_le
#print axioms sqrtT_mul_sqrt_div_le

end GPY.VaughanParameters
