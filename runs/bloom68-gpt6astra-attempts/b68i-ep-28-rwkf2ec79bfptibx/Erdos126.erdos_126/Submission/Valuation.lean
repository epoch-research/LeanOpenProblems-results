import Mathlib

/-!
# Rational ratios and signed ultrametric valuations

The ratio `(b - a) / (b + a)` satisfies a rational addition law. This yields
both a denominator quasi-triangle inequality and coherent signed ultrametric
valuations, uniformly for every prime including 2.
-/

set_option autoImplicit false

namespace PolynomialValuationAudit

/-- Signed Cayley ratio on positive rational vertices. -/
def rho (a b : ℚ) : ℚ := (b - a) / (b + a)

lemma rho_abs_lt_one {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : |rho a b| < 1 := by
  have hab : 0 < b + a := add_pos hb ha
  rw [rho, abs_div, abs_of_pos hab, div_lt_one hab, abs_lt]
  constructor <;> linarith

/-- No ordering of the three positive vertices is needed. -/
theorem rho_subtraction {x b c : ℚ} (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) :
    rho b c = (rho x c - rho x b) / (1 - rho x b * rho x c) := by
  have hxb : b + x ≠ 0 := ne_of_gt (add_pos hb hx)
  have hxc : c + x ≠ 0 := ne_of_gt (add_pos hc hx)
  have hbc : c + b ≠ 0 := ne_of_gt (add_pos hc hb)
  have hdeneq : 1 - rho x b * rho x c = 2 * x * (b + c) / ((b + x) * (c + x)) := by
    dsimp [rho]
    field_simp
    ring
  have hden : 1 - rho x b * rho x c ≠ 0 := by
    rw [hdeneq]
    positivity
  apply (eq_div_iff hden).mpr
  dsimp [rho]
  field_simp
  ring

/-- Exact reduced-denominator bound for the rational group law. -/
theorem hyperbolic_den_bound (u v : ℚ) (hu : |u| < 1) (hv : |v| < 1) :
    ((v - u) / (1 - u * v)).den < 2 * u.den * v.den := by
  have hQu : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hQv : (0 : ℚ) < v.den := by exact_mod_cast v.den_pos
  have hU : |u.num| < (u.den : ℤ) := by
    rw [← u.num_div_den, abs_div, abs_of_pos hQu, div_lt_one hQu] at hu
    exact_mod_cast hu
  have hV : |v.num| < (v.den : ℤ) := by
    rw [← v.num_div_den, abs_div, abs_of_pos hQv, div_lt_one hQv] at hv
    exact_mod_cast hv
  have hQuZ : (0 : ℤ) < u.den := by exact_mod_cast u.den_pos
  have hQvZ : (0 : ℤ) < v.den := by exact_mod_cast v.den_pos
  have hprod : |u.num * v.num| < (u.den : ℤ) * v.den := by
    rw [abs_mul]
    calc
      |u.num| * |v.num| ≤ |u.num| * (v.den : ℤ) :=
        mul_le_mul_of_nonneg_left hV.le (abs_nonneg _)
      _ < (u.den : ℤ) * v.den := mul_lt_mul_of_pos_right hU hQvZ
  let D : ℤ := (u.den : ℤ) * v.den - u.num * v.num
  have hD : 0 < D := by
    dsimp [D]
    have h := le_abs_self (u.num * v.num)
    linarith
  have hDlt : D < 2 * (u.den : ℤ) * v.den := by
    dsimp [D]
    have h := neg_abs_le (u.num * v.num)
    linarith
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hD
  have hfrac : (v - u) / (1 - u * v) =
      Rat.divInt (v.num * u.den - u.num * v.den) D := by
    rw [Rat.divInt_eq_div]
    conv_lhs => rw [← u.num_div_den, ← v.num_div_den]
    dsimp [D]
    push_cast
    field_simp
  have hdvd := Rat.den_dvd (v.num * u.den - u.num * v.den) D
  rw [← hfrac] at hdvd
  have hle := Int.le_of_dvd hD hdvd
  have hout : (((v - u) / (1 - u * v)).den : ℤ) < 2 * (u.den : ℤ) * v.den :=
    lt_of_le_of_lt hle hDlt
  exact_mod_cast hout

/-- The claimed quasi-triangle is valid even when an intermediate vertex repeats. -/
theorem rho_den_quasitriangle {x b c : ℚ} (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) :
    (rho b c).den < 2 * (rho x b).den * (rho x c).den := by
  rw [rho_subtraction hx hb hc]
  exact hyperbolic_den_bound _ _ (rho_abs_lt_one hx hb) (rho_abs_lt_one hx hc)

lemma small_rat_den_ge_two (u : ℚ) (hu : |u| < 1) (hne : u ≠ 0) : 2 ≤ u.den := by
  have hQ : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
  have hU : |u.num| < (u.den : ℤ) := by
    rw [← u.num_div_den, abs_div, abs_of_pos hQ, div_lt_one hQ] at hu
    exact_mod_cast hu
  have hnum : u.num ≠ 0 := Rat.num_ne_zero.mpr hne
  have hpos : (0 : ℤ) < |u.num| := abs_pos.mpr hnum
  omega

/-- This is exactly the three-point inequality required by the formal cover theorem. -/
theorem rho_log_den_quasitriangle {x b c : ℚ}
    (hx : 0 < x) (hb : 0 < b) (hc : 0 < c) (hbc : b ≠ c) :
    Real.log ((rho b c).den : ℝ) ≤
      2 * (Real.log ((rho x b).den : ℝ) + Real.log ((rho x c).den : ℝ)) := by
  have hprod : 2 ≤ (rho x b).den * (rho x c).den := by
    by_cases hxb : b = x
    · have hxc : c ≠ x := by intro h; exact hbc (hxb.trans h.symm)
      have hc0 : rho x c ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxc) (ne_of_gt (add_pos hc hx))
      have htwo := small_rat_den_ge_two _ (rho_abs_lt_one hx hc) hc0
      have hone := (rho x b).den_pos
      nlinarith
    · have hb0 : rho x b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hxb) (ne_of_gt (add_pos hb hx))
      have htwo := small_rat_den_ge_two _ (rho_abs_lt_one hx hb) hb0
      have hone := (rho x c).den_pos
      nlinarith
  have hq := rho_den_quasitriangle hx hb hc
  have hsq : (rho b c).den ≤ ((rho x b).den * (rho x c).den) ^ 2 := by nlinarith
  have hreal : ((rho b c).den : ℝ) ≤
      (((rho x b).den : ℝ) * ((rho x c).den : ℝ)) ^ 2 := by exact_mod_cast hsq
  have hpos : (0 : ℝ) < (rho b c).den := by exact_mod_cast (rho b c).den_pos
  have h1 : ((rho x b).den : ℝ) ≠ 0 := by exact_mod_cast (rho x b).den_ne_zero
  have h2 : ((rho x c).den : ℝ) ≠ 0 := by exact_mod_cast (rho x c).den_ne_zero
  have hlog := Real.log_le_log hpos hreal
  simpa only [Real.log_pow, Real.log_mul h1 h2, Nat.cast_ofNat] using hlog

variable {p : ℕ} [Fact p.Prime]

lemma val_sub_lower {u v : ℚ} (hvu : v - u ≠ 0) :
    min (padicValRat p v) (padicValRat p u) ≤ padicValRat p (v - u) := by
  simpa only [sub_eq_add_neg, padicValRat.neg] using
    (padicValRat.min_le_padicValRat_add (p := p) (q := v) (r := -u) (by simpa only [sub_eq_add_neg] using hvu))

lemma val_sub_eq {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) (hvu : v - u ≠ 0)
    (hval : padicValRat p v ≠ padicValRat p u) :
    padicValRat p (v - u) = min (padicValRat p v) (padicValRat p u) := by
  simpa only [sub_eq_add_neg, padicValRat.neg] using
    (padicValRat.add_eq_min (p := p) (q := v) (r := -u)
      (by simpa only [sub_eq_add_neg] using hvu) hv (neg_ne_zero.mpr hu) (by simpa using hval))

/-- The four valuation sign cases, separated from the p-adic API. -/
lemma sign_cases (a b c d : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hnl : min b a ≤ c) (hne : b ≠ a → c = min b a)
    (hdl : min 0 (a + b) ≤ d) (hde : a + b ≠ 0 → d = min 0 (a + b)) :
    min |a| |b| ≤ |c - d| ∧ (0 < c - d ↔ (0 < a ↔ 0 < b)) := by
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · have hd := hde (by omega)
    have hc : 0 < c - d := by omega
    rw [abs_of_neg ha, abs_of_neg hb, abs_of_pos hc]
    constructor <;> omega
  · have hn := hne (by omega)
    have hc : c - d < 0 := by omega
    rw [abs_of_neg ha, abs_of_pos hb, abs_of_neg hc]
    constructor <;> omega
  · have hn := hne (by omega)
    have hc : c - d < 0 := by omega
    rw [abs_of_pos ha, abs_of_neg hb, abs_of_neg hc]
    constructor <;> omega
  · have hd := hde (by omega)
    have hc : 0 < c - d := by omega
    rw [abs_of_pos ha, abs_of_pos hb, abs_of_pos hc]
    constructor <;> omega

/-- Signed ultrametricity follows directly from the ratio law. A positive output
valuation means the two input valuations have the same sign. This applies at p=2
without a special congruence argument. -/
theorem hyperbolic_valuation {u v : ℚ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hvu : v - u ≠ 0) (hden : 1 - u * v ≠ 0)
    (huval : padicValRat p u ≠ 0) (hvval : padicValRat p v ≠ 0) :
    min |padicValRat p u| |padicValRat p v| ≤
        |padicValRat p ((v - u) / (1 - u * v))| ∧
      (0 < padicValRat p ((v - u) / (1 - u * v)) ↔
        (0 < padicValRat p u ↔ 0 < padicValRat p v)) := by
  have hmul := padicValRat.mul (p := p) hu hv
  have hnl := val_sub_lower (p := p) hvu
  have hne : padicValRat p v ≠ padicValRat p u →
      padicValRat p (v - u) = min (padicValRat p v) (padicValRat p u) :=
    val_sub_eq hu hv hvu
  have hdl : min 0 (padicValRat p u + padicValRat p v) ≤ padicValRat p (1 - u * v) := by
    simpa only [padicValRat.one, hmul] using (val_sub_lower (p := p) hden)
  have hde : padicValRat p u + padicValRat p v ≠ 0 →
      padicValRat p (1 - u * v) = min 0 (padicValRat p u + padicValRat p v) := by
    intro h
    have he := val_sub_eq (p := p) (mul_ne_zero hu hv) one_ne_zero hden (by
      simp only [padicValRat.one, hmul]
      omega)
    simpa only [padicValRat.one, hmul] using he
  rw [padicValRat.div hvu hden]
  exact sign_cases _ _ _ _ huval hvval hnl hne hdl hde

end PolynomialValuationAudit
