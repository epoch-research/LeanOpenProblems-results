import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Pointwise growth of a moment palette

The power bound already covers the whole palette, including the coarse labels. Taking
its `m³`-th root gives a constant independent of the prime and of the chosen dimension.
A fixed multiplicative overhead on the number of colors changes only that constant.
-/

namespace Erdos66.PalettePower

/-- No large-prime threshold is needed for this estimate, even to absorb `C`. -/
theorem le_rpow_two_div_sq {m d N C p : ℕ} (hm : 0 < m) (hd : m^3 ≤ d)
    (h : N^d ≤ C*p^(2*m)) :
    (N : ℝ) ≤ (C : ℝ)^(1/(m : ℝ)^3) * (p : ℝ)^(2/(m : ℝ)^2) := by
  by_cases hz : N = 0
  · subst N; simp only [Nat.cast_zero]; positivity
  have hpow := (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) hd).trans h
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hCexp : (1/(m : ℝ)^3) * ((m^3 : ℕ) : ℝ) = 1 := by
    push_cast; field_simp [hm']
  have hpexp : (2/(m : ℝ)^2) * ((m^3 : ℕ) : ℝ) = ((2*m : ℕ) : ℝ) := by
    push_cast; field_simp [hm']
  apply le_of_pow_le_pow_left₀ (n := m^3) (pow_ne_zero _ hm.ne') (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg C),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg p), hCexp, hpexp, Real.rpow_one, Real.rpow_natCast]
  exact_mod_cast hpow

/-- `A` can be the number of physical colors: for tag and guard labels and two
quarter-bins use `B = 16*K*H`. This is the alphabet-growth hypothesis of RankBudget. -/
theorem scaled_le_rpow_sixteen_div_sq {m d N C p A B : ℕ} (hm : 0 < m) (hp : 1 ≤ p)
    (hd : m^3 ≤ d) (h : N^d ≤ C*p^(2*m)) (hA : A ≤ B*N) :
    (A : ℝ) ≤ ((B : ℝ) * (C : ℝ)^(1/(m : ℝ)^3)) * (p : ℝ)^(16/(m : ℝ)^2) := by
  have hmono : (p : ℝ)^(2/(m : ℝ)^2) ≤ (p : ℝ)^(16/(m : ℝ)^2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
      (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  calc
    (A : ℝ) ≤ (B : ℝ) * N := by exact_mod_cast hA
    _ ≤ (B : ℝ) * ((C : ℝ)^(1/(m : ℝ)^3) * (p : ℝ)^(2/(m : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (le_rpow_two_div_sq hm hd h) (Nat.cast_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hmono (by positivity)

end Erdos66.PalettePower
