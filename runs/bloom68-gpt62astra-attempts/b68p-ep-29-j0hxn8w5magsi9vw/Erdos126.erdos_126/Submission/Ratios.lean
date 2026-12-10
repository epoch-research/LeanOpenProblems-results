import FormalConjecturesUtil

/-! Basic properties of the ratios `(x - y) / (x + y)` used to study the prime
support of sums of distinct positive integers. -/

namespace Erdos126.Aux

def ratio (x y : ℕ) : ℚ := ((x : ℚ) - y) / ((x : ℚ) + y)

noncomputable def weight (p x y : ℕ) : ℝ := Real.log (padicNorm p (ratio x y) : ℝ)

noncomputable def height (x y : ℕ) : ℝ := Real.log ((ratio x y).den : ℝ)

@[simp] theorem ratio_self (x : ℕ) : ratio x x = 0 := by simp [ratio]

theorem ratio_swap (x y : ℕ) : ratio x y = -ratio y x := by
  simp only [ratio, ← neg_div, neg_sub, add_comm (y : ℚ)]

@[simp] theorem weight_self (p x : ℕ) : weight p x x = 0 := by simp [weight]

theorem weight_swap (p x y : ℕ) : weight p x y = weight p y x := by
  simp only [weight, ratio_swap x y, padicNorm.neg]

@[simp] theorem height_self (x : ℕ) : height x x = 0 := by simp [height]

theorem ratio_ne_zero {x y : ℕ} (hx : 0 < x) (hxy : x ≠ y) : ratio x y ≠ 0 := by
  apply div_ne_zero
  · exact sub_ne_zero.mpr (by exact_mod_cast hxy)
  · positivity

theorem ratio_abs_lt_one {x y : ℕ} (hx : 0 < x) (hy : 0 < y) : |ratio x y| < 1 := by
  have hd : 0 < (x : ℚ) + y := by positivity
  rw [ratio, abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
  constructor <;> linarith [show (0 : ℚ) < x by exact_mod_cast hx, show (0 : ℚ) < y by exact_mod_cast hy]

theorem ratio_comp {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ratio x y = (ratio x z - ratio y z) / (1 - ratio x z * ratio y z) := by
  unfold ratio
  have h₁ : (x : ℚ) + y ≠ 0 := by positivity
  have h₂ : (x : ℚ) + z ≠ 0 := by positivity
  have h₃ : (y : ℚ) + z ≠ 0 := by positivity
  have h₄ : ((x : ℚ) + z) * (y + z) - (x - z) * (y - z) ≠ 0 := by
    have hx' : (0 : ℚ) < x := by exact_mod_cast hx
    have hy' : (0 : ℚ) < y := by exact_mod_cast hy
    have hz' : (0 : ℚ) < z := by exact_mod_cast hz
    nlinarith [mul_pos hx' hz', mul_pos hy' hz']
  field_simp
  ring

end Erdos126.Aux
