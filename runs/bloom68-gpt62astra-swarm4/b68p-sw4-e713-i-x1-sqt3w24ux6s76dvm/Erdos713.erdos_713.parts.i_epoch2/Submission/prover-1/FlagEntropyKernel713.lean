import Submission.FlagWalkDefs

/-! # Powers and stationary marginals of a finite reversible flag kernel -/

set_option warningAsError true

namespace FlagWalk.Complex
open Finset
set_option linter.style.openClassical false
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} (C : FlagWalk.Complex G)

/-- The `t`-step transition kernel, including the identity at time zero. -/
noncomputable def powK : ℕ → C.F → C.F → ℝ
  | 0, x, z => if x = z then 1 else 0
  | t + 1, x, z => ∑ y, C.K x y * powK t y z

@[simp] theorem powK_zero (x z : C.F) : C.powK 0 x z = if x = z then 1 else 0 := rfl

theorem powK_succ (t : ℕ) (x z : C.F) :
    C.powK (t+1) x z = ∑ y, C.K x y * C.powK t y z := rfl

@[simp] theorem powK_one (x z : C.F) : C.powK 1 x z = C.K x z := by
  simp [powK_succ, mul_ite]

theorem powK_nonneg (t : ℕ) (x z : C.F) : 0 ≤ C.powK t x z := by
  induction t generalizing x with
  | zero => simp only [powK_zero]; split <;> norm_num
  | succ t ih => exact sum_nonneg fun y _ => mul_nonneg (C.K_nonneg x y) (ih y)

@[simp] theorem powK_row_sum (t : ℕ) (x : C.F) : ∑ z, C.powK t x z = 1 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    calc
      _ = ∑ y, ∑ z, C.K x y * C.powK t y z := Finset.sum_comm
      _ = 1 := by simp only [← Finset.mul_sum, ih, mul_one, C.row_sum]

theorem powK_le_one (t : ℕ) (x z : C.F) : C.powK t x z ≤ 1 :=
  (single_le_sum (fun y _ => C.powK_nonneg t x y) (mem_univ z)).trans_eq (C.powK_row_sum t x)

/-- Chapman–Kolmogorov convolution. -/
theorem powK_add (t u : ℕ) (x z : C.F) :
    C.powK (t+u) x z = ∑ y, C.powK t x y * C.powK u y z := by
  induction t generalizing x with
  | zero => simp [ite_mul]
  | succ t ih =>
    rw [Nat.succ_add, powK_succ]
    simp only [ih, powK_succ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

/-- A single nonnegative summand in the convolution; in particular positive
successive transitions give a positive endpoint transition. -/
theorem powK_mul_le_add (t u : ℕ) (x y z : C.F) :
    C.powK t x y * C.powK u y z ≤ C.powK (t+u) x z := by
  rw [C.powK_add]
  exact single_le_sum (fun i _ => mul_nonneg (C.powK_nonneg t x i) (C.powK_nonneg u i z))
    (mem_univ y)

/-- Detailed balance at any time, without dividing by stationary weights. -/
theorem powK_balance (t : ℕ) (x z : C.F) :
    C.pi x * C.powK t x z = C.pi z * C.powK t z x := by
  induction t generalizing x z with
  | zero => by_cases h : x = z <;> simp [h, eq_comm]
  | succ t ih =>
    calc
      _ = ∑ y, (C.pi x * C.K x y) * C.powK t y z := by
        simp only [powK_succ, Finset.mul_sum, mul_assoc]
      _ = ∑ y, (C.pi z * C.powK t z y) * C.K y x := by
        apply sum_congr rfl
        intro y _
        rw [C.balance x y, mul_right_comm, ih y z]
      _ = C.pi z * C.powK (t+1) z x := by
        simp only [C.powK_add t 1, powK_one, Finset.mul_sum, mul_assoc]

@[simp] theorem powK_stationary (t : ℕ) (y : C.F) :
    ∑ x, C.pi x * C.powK t x y = C.pi y := by
  calc
    _ = ∑ x, C.pi y * C.powK t y x := sum_congr rfl fun x _ => C.powK_balance t x y
    _ = C.pi y := by rw [← Finset.mul_sum, powK_row_sum, mul_one]

/-- Pointwise time reversal of a stationary triple, also on the boundary of the support. -/
theorem powK_triple_balance (t u : ℕ) (x y z : C.F) :
    C.pi x * C.powK t x y * C.powK u y z = C.pi z * C.powK u z y * C.powK t y x := by
  rw [C.powK_balance t x y, mul_right_comm, C.powK_balance u y z]

end FlagWalk.Complex
