import FormalConjecturesUtil

/-! # A recursive code for subset sums

A word specifies a bit at every vertex of a complete binary tree. `raw` is a
linear encoding of the bits; `count` is their sum. All arithmetic of the raw
code is over the integers (in particular, a step of the code may be negative).
-/

namespace Erdos1Code

def dim : ℕ → ℕ
  | 0 => 1
  | h+1 => 1 + dim h + dim h

def B : ℕ → ℤ
  | 0 => 2
  | h+1 => 2 * B h * B h

def Q : ℕ → ℤ
  | 0 => 1
  | h+1 => Q h * (2 * B h - Q h)

def Word : ℕ → Type
  | 0 => Bool
  | h+1 => Bool × Word h × Word h

def bit (b : Bool) : ℤ := if b then 1 else 0

def raw : (h : ℕ) → Word h → ℤ
  | 0, x => bit x
  | h+1, x => Q (h+1) * bit x.1 + 2 * (B h - Q h) * raw h x.2.1 + 2 * B h * raw h x.2.2

def count : (h : ℕ) → Word h → ℤ
  | 0, x => bit x
  | h+1, x => bit x.1 + count h x.2.1 + count h x.2.2

theorem B_pow (h : ℕ) : B h = (2 : ℤ) ^ dim h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [B, dim, pow_add, ih]

theorem B_pos (h : ℕ) : 0 < B h := by rw [B_pow]; positivity

theorem Q_bounds (h : ℕ) : 0 < Q h ∧ Q h < B h := by
  induction h with
  | zero => decide
  | succ h ih =>
    have hp := B_pos h
    obtain ⟨hq, hlt⟩ := ih
    constructor
    · exact mul_pos hq (by linarith)
    · rw [Q, B]
      nlinarith [sq_nonneg (B h - Q h), mul_pos hp hp]

theorem Q_pos (h : ℕ) : 0 < Q h := (Q_bounds h).1

theorem Q_lt_B (h : ℕ) : Q h < B h := (Q_bounds h).2

theorem Q_odd (h : ℕ) : Odd (Q h) := by
  induction h with
  | zero => exact ⟨0, by rfl⟩
  | succ h ih =>
    rw [Q]
    exact ih.mul ((even_two_mul (B h)).sub_odd ih)

end Erdos1Code
