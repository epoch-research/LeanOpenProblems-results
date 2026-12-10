import Submission.RatioDefs

/-! # Reduced denominators of the signed ratios -/

namespace Erdos126.Aux

/-- Reduction can only remove factors from the denominator `a + b`. -/
theorem r_den_dvd_add {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : (r a b).den ∣ a + b := by
  have hd : ((a + b : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (add_pos ha hb).ne'
  obtain ⟨c, _, hc⟩ := Rat.num_den_mk (q := r a b) (n := (a : ℤ) - b) hd
    (by simp [r, Rat.divInt_eq_div])
  exact Int.natCast_dvd_natCast.mp (Dvd.intro_left c hc.symm)

private theorem abs_num_lt_den {q : ℚ} (h : |q| < 1) : |q.num| < (q.den : ℤ) := by
  simpa only [Rat.num_abs_eq_abs_num, Rat.den_abs_eq_den] using Rat.num_lt_denom_iff.mpr h

/-- For distinct positive inputs the ratio has a nonzero numerator of magnitude
strictly smaller than its denominator. -/
theorem r_den_gt_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    1 < (r a b).den := by
  have hn : 0 < |(r a b).num| := abs_pos.mpr (Rat.num_ne_zero.mpr (r_ne_zero hne))
  have hd := abs_num_lt_den (r_abs_lt_one ha hb)
  omega

/-- Clearing the reduced denominators in the composition law produces a positive
integer denominator at most twice their product. -/
private theorem den_le_of_composition {t u v : ℚ} (hu : |u| < 1) (hv : |v| < 1)
    (h : t * (1 - u * v) = v - u) : t.den ≤ 2 * (u.den * v.den) := by
  let N : ℤ := (u.den : ℤ) * v.num - (v.den : ℤ) * u.num
  let D : ℤ := (u.den : ℤ) * v.den - u.num * v.num
  have hprod : |u.num * v.num| < (u.den : ℤ) * v.den := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg (abs_num_lt_den hu) (abs_num_lt_den hv) (abs_nonneg _) (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hprod
  have hD : 0 < D := sub_pos.mpr hhi
  have hrepr : t = Rat.divInt N D := by
    rw [Rat.divInt_eq_div, eq_div_iff (show (D : ℚ) ≠ 0 by exact_mod_cast hD.ne')]
    simp only [N, D, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num u, ← Rat.mul_den_eq_num v]
    linear_combination (u.den : ℚ) * (v.den : ℚ) * h
  have hdvd : (t.den : ℤ) ∣ D := by rw [hrepr]; exact Rat.den_dvd N D
  have hDle : D ≤ 2 * ((u.den : ℤ) * v.den) := by dsimp only [D]; omega
  exact_mod_cast (Int.le_of_dvd hD hdvd).trans hDle

/-- The largest denominator on the two edges through `z` controls the
reduced denominator on the edge from `x` to `y`. -/
theorem r_den_triangle {z x y : ℕ} (hz : 0 < z) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    (r x y).den ≤ (max (r x z).den (r y z).den) ^ 3 := by
  rw [r_swap z x, r_swap z y, Rat.neg_den (r z x), Rat.neg_den (r z y)]
  let M := max (r z x).den (r z y).den
  have hxM : (r z x).den ≤ M := le_max_left _ _
  have hyM : (r z y).den ≤ M := le_max_right _ _
  have hM : 2 ≤ M := by
    rcases eq_or_ne z x with rfl | hzx
    · exact (r_den_gt_one hz hy hxy).trans_le hyM
    · exact (r_den_gt_one hz hx hzx).trans_le hxM
  calc
    (r x y).den ≤ 2 * ((r z x).den * (r z y).den) :=
      den_le_of_composition (r_abs_lt_one hz hx) (r_abs_lt_one hz hy) (r_identity hz hx hy)
    _ ≤ M * (M * M) := Nat.mul_le_mul hM (Nat.mul_le_mul hxM hyM)
    _ = M ^ 3 := by ring

end Erdos126.Aux
