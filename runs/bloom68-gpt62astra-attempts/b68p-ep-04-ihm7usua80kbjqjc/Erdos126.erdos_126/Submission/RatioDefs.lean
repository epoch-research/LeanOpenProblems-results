import FormalConjecturesUtil

/-! # The signed difference-to-sum ratio and its composition law -/

namespace Erdos126.Aux

/-- Signed ratio of the difference and sum. -/
def r (a b : ℕ) : ℚ := ((a : ℚ) - b) / ((a : ℚ) + b)

theorem r_self (a : ℕ) : r a a = 0 := by simp [r]

theorem r_swap (a b : ℕ) : r b a = -r a b := by unfold r; rw [add_comm (b : ℚ), ← neg_div]; ring

theorem r_abs_lt_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : |r a b| < 1 := by
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  rw [r, abs_div, abs_of_pos (add_pos ha' hb'), div_lt_one (add_pos ha' hb'), abs_lt]
  constructor <;> linarith

theorem r_ne_zero {a b : ℕ} (h : a ≠ b) : r a b ≠ 0 := by
  have hh : a + b ≠ 0 := by omega
  apply div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h))
  exact_mod_cast hh

/-- Composition law used for the reduced denominator and the common-prime star. -/
theorem r_identity {z x y : ℕ} (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) :
    r x y * (1 - r z x * r z y) = r z y - r z x := by
  unfold r
  have hz' : 0 < (z : ℚ) := by exact_mod_cast hz
  have hx' : 0 < (x : ℚ) := by exact_mod_cast hx
  have hy' : 0 < (y : ℚ) := by exact_mod_cast hy
  field_simp
  ring

end Erdos126.Aux
