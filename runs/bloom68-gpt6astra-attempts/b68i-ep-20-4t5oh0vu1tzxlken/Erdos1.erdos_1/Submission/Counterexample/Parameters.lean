import Submission.Counterexample.ParametersBase

/-!
# Elementary invariants of the counterexample parameters

All recurrences are those of `ParametersBase`. In particular, the depth bound below
is a natural-number inequality and does not depend on an asymptotic argument.
-/

namespace Erdos1Counterexample

@[simp] theorem dim_zero : dim 0 = 1 := rfl
@[simp] theorem cubeSize_zero : cubeSize 0 = 2 := rfl
@[simp] theorem modulus_zero : modulus 0 = 1 := rfl
@[simp] theorem multiplier_zero : multiplier 0 = 1 := rfl

theorem dim_succ (k : ℕ) : dim (k + 1) = 2 * dim k + 1 := rfl

theorem cubeSize_succ (k : ℕ) : cubeSize (k + 1) = 2 * cubeSize k ^ 2 := rfl

theorem modulus_succ (k : ℕ) : modulus (k + 1) = modulus k * radix k := rfl

theorem multiplier_succ (k : ℕ) :
    multiplier (k + 1) = multiplier k * (cubeSize k - modulus k) := rfl

theorem dim_pos (k : ℕ) : 0 < dim k := by
  cases k with
  | zero => decide
  | succ k => rw [dim_succ]; omega

theorem cubeSize_pos (k : ℕ) : 0 < cubeSize k := by
  induction k with
  | zero => decide
  | succ k ih => rw [cubeSize_succ]; positivity

theorem modulus_lt_cubeSize (k : ℕ) : modulus k < cubeSize k := by
  induction k with
  | zero => decide
  | succ k ih =>
      change modulus k * (2 * cubeSize k - modulus k) < 2 * cubeSize k ^ 2
      have hq : 0 < 2 * cubeSize k - modulus k := by omega
      calc
        modulus k * (2 * cubeSize k - modulus k)
            < cubeSize k * (2 * cubeSize k - modulus k) :=
          Nat.mul_lt_mul_of_pos_right ih hq
        _ ≤ cubeSize k * (2 * cubeSize k) :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ = 2 * cubeSize k ^ 2 := by ring

theorem modulus_le_cubeSize (k : ℕ) : modulus k ≤ cubeSize k :=
  (modulus_lt_cubeSize k).le

theorem radix_pos (k : ℕ) : 0 < radix k := by
  have h := modulus_lt_cubeSize k
  unfold radix
  omega

theorem modulus_pos (k : ℕ) : 0 < modulus k := by
  induction k with
  | zero => decide
  | succ k ih => rw [modulus_succ]; exact Nat.mul_pos ih (radix_pos k)

theorem multiplier_pos (k : ℕ) : 0 < multiplier k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [multiplier_succ]
      exact Nat.mul_pos ih (Nat.sub_pos_of_lt (modulus_lt_cubeSize k))

theorem multiplier_le_modulus (k : ℕ) : multiplier k ≤ modulus k := by
  induction k with
  | zero => decide
  | succ k ih =>
      change multiplier k * (cubeSize k - modulus k) ≤
        modulus k * (2 * cubeSize k - modulus k)
      exact Nat.mul_le_mul ih (Nat.sub_le_sub_right (by omega) _)

theorem cubeSize_eq_pow (k : ℕ) : cubeSize k = 2 ^ dim k := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [cubeSize_succ, dim_succ, ih, pow_succ (2 : ℕ) (2 * dim k),
        Nat.mul_comm 2 (dim k), pow_mul]
      ring

theorem radix_add_modulus (k : ℕ) : radix k + modulus k = 2 * cubeSize k := by
  unfold radix
  exact Nat.sub_add_cancel (by have h := modulus_le_cubeSize k; omega)

theorem alpha_pos (k : ℕ) : 0 < alpha k := by
  unfold alpha
  exact Nat.mul_pos (by decide) (Nat.sub_pos_of_lt (modulus_lt_cubeSize k))

theorem beta_pos (k : ℕ) : 0 < beta k := by
  unfold beta
  exact Nat.mul_pos (by decide) (cubeSize_pos k)

theorem alpha_add_modulus (k : ℕ) : alpha k + modulus k = radix k := by
  have h := modulus_le_cubeSize k
  unfold alpha radix
  omega

theorem alpha_add_beta (k : ℕ) : alpha k + beta k = 2 * radix k := by
  have h₁ := alpha_add_modulus k
  have h₂ := radix_add_modulus k
  unfold beta
  omega

theorem modulus_odd (k : ℕ) : Odd (modulus k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [modulus_succ]
      apply ih.mul
      unfold radix
      exact Nat.Even.sub_odd (by have h := modulus_le_cubeSize k; omega)
        (even_two_mul _) ih

theorem cubeSize_coprime_modulus (k : ℕ) : Nat.Coprime (cubeSize k) (modulus k) := by
  rw [cubeSize_eq_pow]
  exact (modulus_odd k).coprime_two_left.pow_left _

/-- The modulus density decreases at least as fast as `2 / (k + 4)`. -/
theorem modulus_mul_depth_le (k : ℕ) : modulus k * (k + 4) ≤ 2 * cubeSize k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hq : radix k ≤ 2 * cubeSize k := Nat.sub_le _ _
      calc
        modulus (k + 1) * (k + 1 + 4)
            = modulus k * (k + 4) * radix k + modulus k * radix k := by
          rw [modulus_succ]
          ring
        _ ≤ (2 * cubeSize k) * radix k + modulus k * radix k :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
        _ ≤ (2 * cubeSize k) * radix k + modulus k * (2 * cubeSize k) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _
        _ = (2 * cubeSize k) * (radix k + modulus k) := by ring
        _ = 2 * cubeSize (k + 1) := by
          rw [radix_add_modulus, cubeSize_succ]
          ring

end Erdos1Counterexample
