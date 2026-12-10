import Submission.Ratios

/-! Local weight and height inequalities for the ratios `(x - y) / (x + y)`. -/

namespace Erdos126.Aux

theorem local_triangle {p x y z : ℕ} (hp : Nat.Prime p) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : 0 < weight p x z + weight p y z) :
    weight p x y ≤ max (weight p x z) (weight p y z) - (weight p x z + weight p y z) := by
  let : Fact p.Prime := ⟨hp⟩
  let u := ratio x z
  let v := ratio y z
  let a := padicNorm p u
  let b := padicNorm p v
  have norm_pos {q : ℚ} (hq : q ≠ 0) : 0 < padicNorm p q :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero hq).symm
  have ha : 0 < (a : ℝ) := by exact_mod_cast norm_pos (ratio_ne_zero hx hxz)
  have hb : 0 < (b : ℝ) := by exact_mod_cast norm_pos (ratio_ne_zero hy hyz)
  have hlog : Real.log ((a : ℝ) * b) = weight p x z + weight p y z := Real.log_mul ha.ne' hb.ne'
  have hab : 1 < a * b := by
    have h := (Real.log_pos_iff (mul_pos ha hb).le).mp (hlog.trans_gt hs)
    exact_mod_cast h
  -- The product dominates 1 in the denominator of the composition formula.
  have hd : padicNorm p (1 - u * v) = a * b := by
    have hlt : padicNorm p 1 < padicNorm p (-(u * v)) := by
      simpa only [padicNorm.one, padicNorm.neg, padicNorm.mul] using hab
    rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le,
      padicNorm.neg, padicNorm.mul]
  have hbound : padicNorm p (ratio x y) ≤ max a b / (a * b) := by
    rw [ratio_comp hx hy hz, padicNorm.div, hd]
    exact div_le_div_of_nonneg_right padicNorm.sub (zero_le_one.trans hab.le)
  have hpos : 0 < (padicNorm p (ratio x y) : ℝ) := by
    exact_mod_cast norm_pos (ratio_ne_zero hx hxy)
  calc
    weight p x y ≤ Real.log (max (a : ℝ) b / ((a : ℝ) * b)) :=
      Real.log_le_log hpos (by exact_mod_cast hbound)
    _ = _ := by
      rw [Real.log_div (ha.trans_le (le_max_left _ _)).ne' (mul_pos ha hb).ne',
        Real.strictMonoOn_log.monotoneOn.map_max ha hb, hlog]
      rfl

private theorem abs_num_lt_den {u : ℚ} (hu : |u| < 1) : |u.num| < (u.den : ℤ) := by
  simpa only [Rat.num_abs_eq_abs_num, Rat.den_abs_eq_den] using Rat.num_lt_denom_iff.mpr hu

private theorem one_lt_ratio_den {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    1 < (ratio x y).den := by
  have hn := abs_pos.mpr (Rat.num_ne_zero.mpr (ratio_ne_zero hx hxy))
  have hd := abs_num_lt_den (ratio_abs_lt_one hx hy)
  omega

theorem height_pos {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) : 0 < height x y := by
  apply Real.log_pos
  exact_mod_cast one_lt_ratio_den hx hy hxy

/-- Before reduction the composed fraction has denominator `u.den * v.den - u.num * v.num`. -/
private theorem comp_den_bound {u v : ℚ} (hu : |u| < 1) (hv : |v| < 1) :
    ((u - v) / (1 - u * v)).den ≤ 2 * (u.den * v.den) := by
  let n : ℤ := u.num * v.den - u.den * v.num
  let d : ℤ := (u.den : ℤ) * v.den - u.num * v.num
  have habs : |u.num * v.num| < (u.den : ℤ) * v.den := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg (abs_num_lt_den hu) (abs_num_lt_den hv) (abs_nonneg _) (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hd : 0 < d := sub_pos.mpr hhi
  have hupper : d ≤ 2 * ((u.den : ℤ) * v.den) := by
    dsimp [d]
    linarith only [hlo]
  have hrep : (u - v) / (1 - u * v) = Rat.divInt n d := by
    have hj : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
    have hl : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_ne_zero
    conv_lhs =>
      rw [← u.num_div_den, ← v.num_div_den, div_sub_div _ _ hj hl, div_mul_div_comm,
        one_sub_div (mul_ne_zero hj hl), div_div_div_cancel_right₀ (mul_ne_zero hj hl)]
    simp [n, d, Rat.divInt_eq_div]
  rw [hrep]
  exact_mod_cast (Int.le_of_dvd hd (Rat.den_dvd n d)).trans hupper

theorem height_diameter {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxy : x ≠ y) :
    height x y ≤ 4 * max (height x z) (height y z) := by
  let u := ratio x z
  let v := ratio y z
  have htwo : 2 ≤ u.den * v.den := by
    have h : x ≠ z ∨ y ≠ z := by omega
    rcases h with hxz | hyz
    · exact (one_lt_ratio_den hx hz hxz).trans_le (Nat.le_mul_of_pos_right _ v.den_pos)
    · exact (one_lt_ratio_den hy hz hyz).trans_le (Nat.le_mul_of_pos_left _ u.den_pos)
  have hd : (ratio x y).den ≤ (u.den * v.den) ^ 2 := by
    calc
      (ratio x y).den = ((u - v) / (1 - u * v)).den := congrArg Rat.den (ratio_comp hx hy hz)
      _ ≤ 2 * (u.den * v.den) := comp_den_bound (ratio_abs_lt_one hx hz) (ratio_abs_lt_one hy hz)
      _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ htwo
  calc
    height x y ≤ Real.log (((u.den : ℝ) * v.den) ^ 2) :=
      Real.log_le_log (by exact_mod_cast (ratio x y).den_pos) (by exact_mod_cast hd)
    _ = 2 * (height x z + height y z) := by
      rw [Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr u.den_ne_zero)
        (Nat.cast_ne_zero.mpr v.den_ne_zero)]
      rfl
    _ ≤ _ := by
      linarith [le_max_left (height x z) (height y z), le_max_right (height x z) (height y z)]

end Erdos126.Aux
