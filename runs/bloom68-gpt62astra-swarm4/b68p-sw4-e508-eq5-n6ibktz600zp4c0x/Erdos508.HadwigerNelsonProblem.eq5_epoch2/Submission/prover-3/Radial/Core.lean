import Mathlib

noncomputable section

namespace Radial

/-- Infinitesimal reals. -/
def Tiny (x : ℝ*) : Prop := ∀ r : ℝ, 0 < r → |x| < (r : ℝ*)

theorem tiny_zero : Tiny 0 := by intro r hr; simpa using hr

theorem tiny_add {x y : ℝ*} (hx : Tiny x) (hy : Tiny y) : Tiny (x + y) := by
  intro r hr
  calc
    |x+y| ≤ |x|+|y| := abs_add_le _ _
    _ < ((r/2 : ℝ) : ℝ*) + ((r/2 : ℝ) : ℝ*) := add_lt_add (hx _ (half_pos hr)) (hy _ (half_pos hr))
    _ = (r : ℝ*) := by norm_cast; ring

theorem tiny_neg {x : ℝ*} (hx : Tiny x) : Tiny (-x) := by simpa [Tiny] using hx

def infinitesimals : AddSubgroup ℝ* where
  carrier := {x | Tiny x}
  zero_mem' := tiny_zero
  add_mem' := tiny_add
  neg_mem' := tiny_neg

abbrev I := ↥infinitesimals

end Radial
