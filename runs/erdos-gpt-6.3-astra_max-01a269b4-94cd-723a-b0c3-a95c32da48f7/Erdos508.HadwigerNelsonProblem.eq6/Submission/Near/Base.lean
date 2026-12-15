import Mathlib

/-! A lattice formulation of the forbidden-interval problem. -/

namespace Near508

abbrev C := Fin 6
abbrev K := ZMod 2
abbrev V := Finset C
abbrev Grid := ℤ × ℤ
abbrev Face := Grid × Bool

noncomputable section
open Complex

def ex : Grid := (1,0)
def ey : Grid := (0,1)
def pos (p : Grid) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

@[simp] theorem pos_add (p q : Grid) : pos (p + q) = pos p + pos q := by
  simp [pos, add_mul]; ring
@[simp] theorem pos_sub (p q : Grid) : pos (p - q) = pos p - pos q := by
  simp [pos, sub_mul]; ring
@[simp] theorem pos_ex : pos ex = 1 := by simp [ex,pos]
@[simp] theorem pos_ey : pos ey = I := by simp [ey,pos]

def Avoids (f : ℂ → C) (r : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ 20*r → ‖y‖ ≤ 20*r → |dist x y - r| < 20 → f x ≠ f y

def edge (a b i j : C) : K := if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

def cell (w : Grid → Grid → K) (p : Grid) : K :=
  w p (p + ex) + w (p + ey) (p + ey + ex) + w p (p + ey) + w (p + ex) (p + ex + ey)

def eColor (f : ℂ → C) (a b : C) (p q : Grid) : K := edge a b (f (pos p)) (f (pos q))

theorem twice (x : K) : x + x = 0 := by revert x; decide

theorem Keq (x : K) : x = 0 ∨ x = 1 := by revert x; decide

theorem add_pair {x y : K} (h : x + y = 0) : x = y :=
  add_right_cancel (b := y) (show x + y = y + y by rw [h,twice])

end
end Near508
