import Submission.Gap

/-!
# Denominators and numerators of normalized differences

For positive `a`, `b`, `c`, write `gap a b = u/v` and `gap a c = w/z` in lowest terms.
Then `gap b c = (w*v - u*z)/(v*z - u*w)`. The size and divisibility of this unreduced
fraction control the denominator and numerator of the reduced gap.
-/

namespace Erdos126Aux

/-- The denominator remaining after reduction divides the original sum. -/
theorem gap_den_dvd {a b : ℕ} (h : 0 < a + b) : (gap a b).den ∣ a + b := by
  have hq : gap a b = Rat.divInt ((a : ℤ) - b) (↑(a + b)) := by
    simp [gap, Rat.divInt_eq_div]
  obtain ⟨t, _, ht⟩ := Rat.num_den_mk (Int.natCast_ne_zero.mpr h.ne') hq
  exact Int.natCast_dvd_natCast.mp (Dvd.intro_left t ht.symm)

private theorem gap_abs_num_lt_den {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |(gap a b).num| < ((gap a b).den : ℤ) := by
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℚ) := by exact_mod_cast hb
  have hs : 0 < (a : ℚ) + b := add_pos ha' hb'
  have h : |gap a b| < 1 := by
    rw [gap, abs_div, abs_of_pos hs, div_lt_iff₀ hs, one_mul, abs_lt]
    constructor <;> linarith
  simpa only [Rat.num_abs_eq_abs_num, Rat.den_abs_eq_den] using Rat.num_lt_denom_iff.mpr h

private theorem gap_den_swap (a b : ℕ) : (gap a b).den = (gap b a).den := by
  have h : gap a b = -gap b a := by rw [gap, gap, ← neg_div, neg_sub, add_comm (b : ℚ)]
  rw [h, Rat.neg_den]

/-- Numerator of `(y - x) / (1 - x*y)` before reducing the fraction. -/
private def rawNum (x y : ℚ) : ℤ := y.num * x.den - x.num * y.den

/-- Denominator of `(y - x) / (1 - x*y)` before reducing the fraction. -/
private def rawDen (x y : ℚ) : ℤ := (x.den : ℤ) * y.den - x.num * y.num

private theorem rawDen_bounds {x y : ℚ} (hx : |x.num| < (x.den : ℤ))
    (hy : |y.num| < (y.den : ℤ)) :
    0 < rawDen x y ∧ rawDen x y ≤ 2 * (x.den : ℤ) * y.den := by
  have h : |x.num * y.num| < (x.den : ℤ) * y.den := by
    rw [abs_mul]
    calc
      |x.num| * |y.num| ≤ (x.den : ℤ) * |y.num| := mul_le_mul_of_nonneg_right hx.le (abs_nonneg _)
      _ < (x.den : ℤ) * y.den := mul_lt_mul_of_pos_left hy (by exact_mod_cast x.den_pos)
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  unfold rawDen
  constructor <;> linarith

/-- The normalized difference identity, with the two input denominators cleared. -/
private theorem gap_eq_raw {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    gap b c = Rat.divInt (rawNum (gap a b) (gap a c)) (rawDen (gap a b) (gap a c)) := by
  let x := gap a b
  let y := gap a c
  change gap b c = Rat.divInt (rawNum x y) (rawDen x y)
  have hcross : gap b c * (1 - x * y) = y - x := by
    dsimp only [x, y, gap]
    have hab : (a : ℚ) + b ≠ 0 := by positivity
    have hac : (a : ℚ) + c ≠ 0 := by positivity
    have hbc : (b : ℚ) + c ≠ 0 := by positivity
    field_simp [hab, hac, hbc]
    ring
  have hd := (rawDen_bounds (x := x) (y := y)
    (gap_abs_num_lt_den ha hb) (gap_abs_num_lt_den ha hc)).1
  rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast hd.ne')]
  simp only [rawDen, rawNum, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ← x.mul_den_eq_num, ← y.mul_den_eq_num]
  linear_combination (x.den : ℚ) * (y.den : ℚ) * hcross

/-- Two gaps with a common endpoint bound the denominator of the third gap. -/
theorem gap_den_triangle {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (gap a c).den ≤ 2 * (gap a b).den * (gap c b).den := by
  let x := gap b a
  let y := gap b c
  obtain ⟨hd, hbound⟩ := rawDen_bounds (x := x) (y := y)
    (gap_abs_num_lt_den hb ha) (gap_abs_num_lt_den hb hc)
  have hdiv : ((gap a c).den : ℤ) ∣ rawDen x y := by
    rw [gap_eq_raw hb ha hc]
    exact Rat.den_dvd _ _
  rw [gap_den_swap a b, gap_den_swap c b]
  exact_mod_cast (Int.le_of_dvd hd hdiv).trans hbound

/-- Distinct positive integers have a nonzero gap of absolute value less than one. -/
theorem gap_den_ge_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    2 ≤ (gap a b).den := by
  have hne' : gap a b ≠ 0 := by
    apply div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
    positivity
  have hn := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hne')
  have hlt := gap_abs_num_lt_den ha hb
  rw [Int.abs_eq_natAbs] at hlt
  omega

/-- Reducing `n / d` cannot cancel a factor of `p` when `p ∤ d`. -/
private theorem dvd_num_of_raw {q : ℚ} {n d : ℤ} {p k : ℕ} (hp : p.Prime)
    (hq : q = Rat.divInt n d) (hn : (↑(p ^ k) : ℤ) ∣ n) (hd : ¬(p : ℤ) ∣ d) :
    p ^ k ∣ q.num.natAbs := by
  have hd0 : d ≠ 0 := fun h => hd (h ▸ dvd_zero _)
  obtain ⟨t, htn, htd⟩ := Rat.num_den_mk hd0 hq
  have hpt : ¬p ∣ t.natAbs := by
    intro ht
    apply hd
    rw [htd]
    exact dvd_mul_of_dvd_left (Int.natCast_dvd.mpr ht) _
  apply ((hp.coprime_iff_not_dvd.mpr hpt).pow_left k).dvd_of_dvd_mul_left
  simpa only [htn, Int.natAbs_mul] using Int.natCast_dvd.mp hn

/-- A prime power shared by two gap denominators divides the numerator of the third gap. -/
theorem gap_num_dvd_of_den {a b c p k : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p.Prime) (hk : 0 < k) (h1 : p ^ k ∣ (gap a b).den) (h2 : p ^ k ∣ (gap a c).den) :
    p ^ k ∣ (gap b c).num.natAbs := by
  let x := gap a b
  let y := gap a c
  apply dvd_num_of_raw hp (gap_eq_raw ha hb hc)
  · change (↑(p ^ k) : ℤ) ∣ rawNum x y
    exact dvd_sub ((Int.natCast_dvd_natCast.mpr h1).mul_left y.num)
      ((Int.natCast_dvd_natCast.mpr h2).mul_left x.num)
  · have hpx : p ∣ x.den := (dvd_pow_self p hk.ne').trans h1
    have hpy : p ∣ y.den := (dvd_pow_self p hk.ne').trans h2
    have hpnum (q : ℚ) (hq : p ∣ q.den) : ¬p ∣ q.num.natAbs :=
      hp.coprime_iff_not_dvd.mp (q.reduced.symm.coprime_dvd_left hq)
    have huw : ¬(p : ℤ) ∣ x.num * y.num := by
      simpa only [Int.natCast_dvd, Int.natAbs_mul] using hp.not_dvd_mul (hpnum x hpx) (hpnum y hpy)
    have hvz : (p : ℤ) ∣ (x.den : ℤ) * y.den := (Int.natCast_dvd_natCast.mpr hpx).mul_right _
    exact fun hd => huw ((dvd_sub_right hvz).mp hd)

end Erdos126Aux
