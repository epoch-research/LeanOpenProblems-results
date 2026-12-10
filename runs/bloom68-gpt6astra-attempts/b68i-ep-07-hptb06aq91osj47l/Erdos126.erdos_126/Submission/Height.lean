import Submission.Basic

/-!
# Arithmetic height of the signed Cayley ratio

The reduced denominator of `(q + r) / (1 + q * r)` is less than
`2 * q.den * r.den` when `|q|, |r| < 1`.  This gives the logarithmic
triangle inequality, including when some of the indices coincide.
-/

namespace Erdos126Proof

@[simp]
lemma cayleyRatio_self (a : ℕ) : cayleyRatio a a = 0 := by
  simp [cayleyRatio]

lemma cayleyRatio_swap (a b : ℕ) : cayleyRatio b a = -cayleyRatio a b := by
  unfold cayleyRatio
  rw [← neg_div, neg_sub, add_comm]

lemma abs_cayleyRatio_lt_one (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |cayleyRatio a b| < 1 := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hab : (0 : ℚ) < a + b := add_pos ha' hb'
  rw [cayleyRatio, abs_div, abs_of_pos hab, div_lt_one hab, abs_lt]
  constructor <;> linarith

/-- In a reduced rational of absolute value less than one, the numerator
is smaller in absolute value than the denominator. -/
lemma rat_num_natAbs_lt_den (q : ℚ) (hq : |q| < 1) : q.num.natAbs < q.den := by
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : ℚ) < (q.den : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul, abs_of_pos hd]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hq hd
  exact_mod_cast hnum

/-- A nonzero rational of absolute value less than one has denominator at least two. -/
lemma two_le_rat_den (q : ℚ) (hq : |q| < 1) (hq0 : q ≠ 0) : 2 ≤ q.den := by
  have hnum := rat_num_natAbs_lt_den q hq
  have hpos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq0)
  omega

private lemma one_add_mul_pos_of_abs_lt_one (q r : ℚ)
    (hq : |q| < 1) (hr : |r| < 1) : 0 < 1 + q * r := by
  have hmul : |q * r| < 1 := by
    rw [abs_mul]
    calc
      |q| * |r| ≤ |q| * 1 := mul_le_mul_of_nonneg_left hr.le (abs_nonneg q)
      _ = |q| := mul_one _
      _ < 1 := hq
  have := (abs_lt.mp hmul).1
  linarith

/-- The unreduced denominator is positive and is less than twice the product
of the two reduced denominators.  No nonvanishing assumption on the numerator
is needed. -/
lemma rat_cayley_den_lt (q r : ℚ) (hq : |q| < 1) (hr : |r| < 1) :
    ((q + r) / (1 + q * r)).den < 2 * q.den * r.den := by
  have hqnum : |q.num| < (q.den : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast rat_num_natAbs_lt_den q hq
  have hrnum : |r.num| < (r.den : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast rat_num_natAbs_lt_den r hr
  have hmul : |q.num * r.num| < (q.den : ℤ) * r.den := by
    rw [abs_mul]
    calc
      |q.num| * |r.num| ≤ (q.den : ℤ) * |r.num| :=
        mul_le_mul_of_nonneg_right hqnum.le (abs_nonneg _)
      _ < (q.den : ℤ) * r.den :=
        mul_lt_mul_of_pos_left hrnum (by exact_mod_cast q.den_pos)
  have hbounds := abs_lt.mp hmul
  have hdpos : 0 < (q.den : ℤ) * r.den + q.num * r.num := by linarith
  have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hd : (q.den : ℚ) * r.den + (q.num : ℚ) * r.num ≠ 0 := by
    exact_mod_cast ne_of_gt hdpos
  have hrepr : (q + r) / (1 + q * r) =
      Rat.divInt (q.num * r.den + r.num * q.den)
        ((q.den : ℤ) * r.den + q.num * r.num) := by
    calc
      (q + r) / (1 + q * r) =
          (((q.num : ℚ) / q.den + (r.num : ℚ) / r.den) /
            (1 + ((q.num : ℚ) / q.den) * ((r.num : ℚ) / r.den))) := by
        rw [Rat.num_div_den, Rat.num_div_den]
      _ = _ := by
        rw [Rat.divInt_eq_div]
        push_cast
        field_simp [hqd, hrd, hd]
  have hle : (((q + r) / (1 + q * r)).den : ℤ) ≤
      (q.den : ℤ) * r.den + q.num * r.num := by
    rw [hrepr]
    exact Int.le_of_dvd hdpos (Rat.den_dvd _ _)
  have hlt : (((q + r) / (1 + q * r)).den : ℤ) <
      2 * (q.den : ℤ) * r.den := by linarith
  exact_mod_cast hlt

/-- The signed Cayley addition formula; equality of indices is allowed. -/
lemma cayleyRatio_compose (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cayleyRatio a c = (cayleyRatio a b + cayleyRatio b c) /
      (1 + cayleyRatio a b * cayleyRatio b c) := by
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hc' : (0 : ℚ) < c := by exact_mod_cast hc
  have hab : (a : ℚ) + b ≠ 0 := ne_of_gt (add_pos ha' hb')
  have hbc : (b : ℚ) + c ≠ 0 := ne_of_gt (add_pos hb' hc')
  have hac : (a : ℚ) + c ≠ 0 := ne_of_gt (add_pos ha' hc')
  have hd : 1 + cayleyRatio a b * cayleyRatio b c ≠ 0 :=
    ne_of_gt (one_add_mul_pos_of_abs_lt_one _ _
      (abs_cayleyRatio_lt_one a b ha hb) (abs_cayleyRatio_lt_one b c hb hc))
  apply (eq_div_iff hd).mpr
  unfold cayleyRatio
  field_simp [hab, hbc, hac]
  ring

lemma cayleyRatio_den_lt (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (cayleyRatio a c).den < 2 * (cayleyRatio a b).den * (cayleyRatio b c).den := by
  rw [cayleyRatio_compose a b c ha hb hc]
  exact rat_cayley_den_lt _ _
    (abs_cayleyRatio_lt_one a b ha hb) (abs_cayleyRatio_lt_one b c hb hc)

@[simp]
lemma denominatorDistance_self (a : ℕ) : denominatorDistance a a = 0 := by
  simp [denominatorDistance]

lemma denominatorDistance_comm (a b : ℕ) :
    denominatorDistance a b = denominatorDistance b a := by
  simp only [denominatorDistance, cayleyRatio_swap a b, Rat.neg_den]

lemma denominatorDistance_nonneg (a b : ℕ) : 0 ≤ denominatorDistance a b := by
  exact Real.log_natCast_nonneg _

lemma denominatorDistance_gap_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

lemma two_le_cayleyRatio_den (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    2 ≤ (cayleyRatio a b).den := by
  apply two_le_rat_den _ (abs_cayleyRatio_lt_one a b ha hb)
  unfold cayleyRatio
  apply div_ne_zero
  · exact sub_ne_zero.mpr (by exact_mod_cast hab)
  · have ha' : (0 : ℚ) < a := by exact_mod_cast ha
    have hb' : (0 : ℚ) < b := by exact_mod_cast hb
    exact ne_of_gt (add_pos ha' hb')

lemma log_two_le_denominatorDistance (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.log 2 ≤ denominatorDistance a b := by
  apply Real.log_le_log (by norm_num : (0 : ℝ) < 2)
  exact_mod_cast two_le_cayleyRatio_den a b ha hb hab

/-- The logarithmic denominator height satisfies a triangle inequality with
additive error `log 2`.  The three positive indices need not be distinct. -/
lemma denominatorDistance_triangle (a b c : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    denominatorDistance a c ≤
      denominatorDistance a b + denominatorDistance b c + Real.log 2 := by
  have hbound : ((cayleyRatio a c).den : ℝ) ≤
      2 * ((cayleyRatio a b).den : ℝ) * (cayleyRatio b c).den := by
    exact_mod_cast (cayleyRatio_den_lt a b c ha hb hc).le
  have hab : (0 : ℝ) < (cayleyRatio a b).den := by
    exact_mod_cast (cayleyRatio a b).den_pos
  have hbc : (0 : ℝ) < (cayleyRatio b c).den := by
    exact_mod_cast (cayleyRatio b c).den_pos
  have hac : (0 : ℝ) < (cayleyRatio a c).den := by
    exact_mod_cast (cayleyRatio a c).den_pos
  calc
    denominatorDistance a c ≤
        Real.log (2 * ((cayleyRatio a b).den : ℝ) * (cayleyRatio b c).den) :=
      Real.log_le_log hac hbound
    _ = denominatorDistance a b + denominatorDistance b c + Real.log 2 := by
      rw [Real.log_mul (mul_ne_zero (by norm_num) (ne_of_gt hab)) (ne_of_gt hbc),
        Real.log_mul (by norm_num) (ne_of_gt hab)]
      unfold denominatorDistance
      ring

end Erdos126Proof
