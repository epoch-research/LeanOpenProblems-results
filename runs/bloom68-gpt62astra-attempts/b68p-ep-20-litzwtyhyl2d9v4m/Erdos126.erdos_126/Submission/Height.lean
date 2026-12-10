import Submission.Defs

namespace Erdos126

theorem ht_comm (x y : ℕ) : ht x y = ht y x := by
  rw [ht, ht, Nat.gcd_comm y x, max_comm]

theorem ht_self {x : ℕ} (hx : 0 < x) : ht x x = 0 := by
  simp [ht, Nat.div_self hx]

/-- The reduced pair gives exactly the numerator and denominator used by the rational height. -/
private theorem reduced_max_eq_mulHeight₁ (x : ℕ) {y : ℕ} (hy : 0 < y) :
    ((max (x / x.gcd y) (y / x.gcd y) : ℕ) : ℝ) = Height.mulHeight₁ ((x : ℚ) / y) := by
  rw [Rat.mulHeight₁_eq_max, Rat.natCast_div_eq_divInt, Rat.divInt_ofNat]
  simp only [Rat.num_mkRat, Rat.den_mkRat, if_neg hy.ne', Int.natAbs_natCast,
    ← Int.natCast_ediv, Nat.gcd_comm y x]

theorem ht_triangle {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ht x z ≤ ht x y + ht y z := by
  unfold ht
  rw [reduced_max_eq_mulHeight₁ x hy, reduced_max_eq_mulHeight₁ y hz,
    ← Real.log_mul (Height.mulHeight₁_pos _).ne' (Height.mulHeight₁_pos _).ne']
  apply Real.log_le_log (Nat.cast_pos.mpr ((Nat.div_gcd_pos_of_pos_left z hx).trans_le (le_max_left _ _)))
  rw [reduced_max_eq_mulHeight₁ x hz]
  simpa only [div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hy.ne' : (y : ℚ) ≠ 0)] using
    Height.mulHeight₁_mul_le ((x : ℚ) / y) ((y : ℚ) / z)

theorem log_two_le_ht {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    Real.log 2 ≤ ht x y := by
  have hu := Nat.div_gcd_pos_of_pos_left y hx
  have hv := Nat.div_gcd_pos_of_pos_right x hy
  have huv : x / x.gcd y ≠ y / x.gcd y := by
    intro h
    apply hne
    simpa only [Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
      Nat.div_mul_cancel (Nat.gcd_dvd_right x y)] using congrArg (· * x.gcd y) h
  have hm : 2 ≤ max (x / x.gcd y) (y / x.gcd y) := by omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hm)

/-- For positive integers with maximum `m`, their sum lies between `m + 1` and `2m`. -/
private theorem log_add_bounds {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Real.log 2 + Real.log (max u v : ℕ) / 2 ≤ Real.log (u + v : ℕ) ∧
      Real.log (u + v : ℕ) ≤ Real.log (max u v : ℕ) + Real.log 2 := by
  set m := max u v
  have hm : (0 : ℝ) < m := by exact_mod_cast hu.trans_le (le_max_left u v)
  have hlo : m + 1 ≤ u + v := by dsimp only [m]; omega
  have hhi : u + v ≤ m * 2 := by dsimp only [m]; omega
  constructor
  · rw [← Real.log_sqrt hm.le, ← Real.log_mul two_ne_zero (Real.sqrt_pos.mpr hm).ne']
    apply Real.log_le_log (mul_pos two_pos (Real.sqrt_pos.mpr hm))
    calc
      2 * Real.sqrt m ≤ (m : ℝ) + 1 := by
        nlinarith [sq_nonneg (Real.sqrt m - 1), Real.sq_sqrt hm.le]
      _ ≤ _ := by exact_mod_cast hlo
  · rw [← Real.log_mul hm.ne' two_ne_zero]
    exact Real.log_le_log (by exact_mod_cast add_pos hu hv) (by exact_mod_cast hhi)

theorem log_rs_upper {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (rs x y) ≤ ht x y + Real.log 2 :=
  (log_add_bounds (Nat.div_gcd_pos_of_pos_left y hx) (Nat.div_gcd_pos_of_pos_right x hy)).2

theorem log_rs_lower {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Real.log 2 + ht x y / 2 ≤ Real.log (rs x y) :=
  (log_add_bounds (Nat.div_gcd_pos_of_pos_left y hx) (Nat.div_gcd_pos_of_pos_right x hy)).1

end Erdos126
