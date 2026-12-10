import Submission.Core

/-! Arithmetic of the recursive perfect-tag codes. -/

set_option autoImplicit false

namespace Erdos1Counterexample
namespace Codes

/-- Number of Boolean coordinates. -/
def dim : ℕ → ℕ
  | 0 => 1
  | l + 1 => 2 * dim l + 1

/-- Number of Boolean words. -/
def cap (l : ℕ) : ℕ := 2 ^ dim l

/-- The cyclic modulus. -/
def root : ℕ → ℕ
  | 0 => 1
  | l + 1 => root l * (2 * cap l - root l)

@[simp] theorem dim_zero : dim 0 = 1 := rfl
@[simp] theorem dim_succ (l : ℕ) : dim (l+1) = 2 * dim l + 1 := rfl
@[simp] theorem cap_zero : cap 0 = 2 := rfl
@[simp] theorem root_zero : root 0 = 1 := rfl
@[simp] theorem root_succ (l : ℕ) : root (l+1) = root l * (2 * cap l - root l) := rfl

theorem dim_pos (l : ℕ) : 0 < dim l := by cases l <;> simp [dim]

theorem dim_odd (l : ℕ) : Odd (dim l) := by
  cases l with
  | zero => exact ⟨0, rfl⟩
  | succ l => exact ⟨dim l, rfl⟩

@[simp] theorem cap_succ (l : ℕ) : cap (l+1) = 2 * cap l ^ 2 := by
  simp only [cap, dim_succ]
  rw [show 2 * dim l + 1 = dim l + dim l + 1 by omega, pow_add, pow_add]
  ring

theorem cap_pos (l : ℕ) : 0 < cap l := by exact pow_pos (by decide) _

theorem cap_two_le (l : ℕ) : 2 ≤ cap l := by
  have h := dim_pos l
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ dim l := Nat.pow_le_pow_right (by decide) h

theorem root_bounds (l : ℕ) : 0 < root l ∧ root l < cap l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    have hU := cap_pos l
    have hsub : root l ≤ 2 * cap l := by omega
    have heq := Nat.sub_add_cancel hsub
    rw [root_succ, cap_succ]
    constructor
    · exact Nat.mul_pos ih.1 (by omega)
    · nlinarith [sq_nonneg (root l : ℤ)]

theorem root_sub_le (l : ℕ) : root l ≤ 2 * cap l := by
  have h := root_bounds l
  omega

@[simp] theorem root_succ_int (l : ℕ) :
    (root (l+1) : ℤ) = root l * (2 * (cap l : ℤ) - root l) := by
  rw [root_succ, Nat.cast_mul, Nat.cast_sub (root_sub_le l)]
  norm_cast

@[simp] theorem root_succ_real (l : ℕ) :
    (root (l+1) : ℝ) = root l * (2 * (cap l : ℝ) - root l) := by
  rw [root_succ, Nat.cast_mul, Nat.cast_sub (root_sub_le l)]
  norm_cast

theorem root_odd (l : ℕ) : Odd (root l) := by
  induction l with
  | zero => exact ⟨0, rfl⟩
  | succ l ih =>
    rw [root_succ]
    apply ih.mul
    rw [Nat.odd_iff] at ih ⊢
    have hs := Nat.sub_add_cancel (root_sub_le l)
    omega

theorem cap_coprime_root (l : ℕ) : (cap l).Coprime (root l) := by
  exact (root_odd l).coprime_two_left.pow_left _

theorem root_one_lt (l : ℕ) : 1 < root (l+1) := by
  have h := root_bounds l
  have hU := cap_two_le l
  have hs := Nat.sub_add_cancel (root_sub_le l)
  rw [root_succ]
  nlinarith

end Codes
end Erdos1Counterexample
