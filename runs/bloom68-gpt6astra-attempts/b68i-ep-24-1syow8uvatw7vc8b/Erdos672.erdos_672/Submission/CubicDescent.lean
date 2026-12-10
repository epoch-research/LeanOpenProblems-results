import Submission.CubicSquareclasses
import Submission.CubicValuation

/-! Explicit two-isogeny descent for three rational cubes in arithmetic progression. -/

namespace Erdos672.CubicDescent

private def dual (u : ℚ) : ℚ := (u - 18 - 27 / u) / 4

private lemma translate_curve (a b x y : ℚ) (hx : x ≠ 0)
    (h : y ^ 2 = x * (x ^ 2 + a * x + b)) :
    (-b * y / x ^ 2) ^ 2 = b / x * ((b / x) ^ 2 + a * (b / x) + b) := by
  field_simp
  linear_combination b ^ 2 * h

private lemma lift_positive (u v s : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) (hs : u = s ^ 2) :
    ∃ U V : ℚ, U ≠ 0 ∧ V ^ 2 = U * (U ^ 2 - 18 * U - 27) ∧ dual U = u := by
  have hs0 : s ≠ 0 := by intro hs0; simp [hs0] at hs; exact hu hs
  let t := v / s
  have ht : t ^ 2 = u ^ 2 + 9 * u + 27 := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    nlinarith [h]
  let U := 2 * u + 9 + 2 * t
  have hU : U ^ 2 - (4 * u + 18) * U - 27 = 0 := by
    dsimp [U]
    nlinarith [ht]
  have hU0 : U ≠ 0 := by intro hz; rw [hz] at hU; norm_num at hU
  refine ⟨U, 2 * s * U, hU0, ?_, ?_⟩
  · have he : U ^ 2 - 18 * U - 27 = 4 * u * U := by nlinarith [hU]
    rw [he, hs]
    ring
  · dsimp [dual]
    field_simp
    nlinarith [hU]

private lemma lift_negative (U V s : ℚ) (hU : U ≠ 0)
    (h : V ^ 2 = U * (U ^ 2 - 18 * U - 27)) (hs : U = s ^ 2) :
    ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x * (x ^ 2 + 9 * x + 27) ∧
      x + 9 + 27 / x = U := by
  have hs0 : s ≠ 0 := by intro hs0; simp [hs0] at hs; exact hU hs
  let t := V / s
  have ht : t ^ 2 = U ^ 2 - 18 * U - 27 := by
    dsimp [t]
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    nlinarith [h]
  let x := (U - 9 + t) / 2
  have hx : x ^ 2 + (9 - U) * x + 27 = 0 := by
    dsimp [x]
    nlinarith [ht]
  have hx0 : x ≠ 0 := by intro hz; rw [hz] at hx; norm_num at hx
  refine ⟨x, s * x, hx0, ?_, ?_⟩
  · have he : x ^ 2 + 9 * x + 27 = U * x := by nlinarith [hx]
    rw [he, hs]
    ring
  · field_simp
    nlinarith [hx]

private lemma dual_translate (U : ℚ) (hU : U ≠ 0) : dual (-27 / U) = dual U := by
  dsimp [dual]
  field_simp
  ring

private lemma dual_compose (x : ℚ) (hx : x ≠ 0) :
    dual (x + 9 + 27 / x) = duplication x := by
  have hquad := (positive_quadratic x).ne'
  have hU : x + 9 + 27 / x ≠ 0 := by
    intro h0
    apply hquad
    field_simp at h0
    nlinarith [h0]
  have he : x + 9 + 27 / x = (x ^ 2 + 9 * x + 27) / x := by
    field_simp

  rw [he]
  dsimp [dual, duplication]
  field_simp [hx, hquad]
  field_simp [show x * (x + 9) + 27 ≠ 0 by nlinarith [positive_quadratic x]]
  ring

private lemma lift_square_to_double (u v s : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) (hs : u = s ^ 2) :
    ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x * (x ^ 2 + 9 * x + 27) ∧ duplication x = u := by
  obtain ⟨U, V, hU, hV, hdual⟩ := lift_positive u v s hu h hs
  rcases squareclasses_negative U V hU hV with ⟨w, hw⟩ | ⟨w, hw⟩
  · obtain ⟨x, y, hx, hy, hphi⟩ := lift_negative U V w hU hV hw
    refine ⟨x, y, hx, hy, ?_⟩
    rw [← dual_compose x hx, hphi, hdual]
  · have hw0 : w ≠ 0 := by intro hz; simp [hz] at hw; exact hU hw
    have hU' : -27 / U ≠ 0 := div_ne_zero (by norm_num) hU
    have hV' : (27 * V / U ^ 2) ^ 2 =
        (-27 / U) * ((-27 / U) ^ 2 - 18 * (-27 / U) - 27) := by
      simpa only [neg_neg, neg_mul, sub_eq_add_neg] using
        translate_curve (-18) (-27) U V hU (by nlinarith [hV])
    have hs' : -27 / U = (3 / w) ^ 2 := by
      rw [hw]
      field_simp
      ring
    obtain ⟨x, y, hx, hy, hphi⟩ := lift_negative (-27 / U) (27 * V / U ^ 2)
      (3 / w) hU' hV' hs'
    refine ⟨x, y, hx, hy, ?_⟩
    rw [← dual_compose x hx, hphi, dual_translate U hU, hdual]

/-- Every nonzero point has, up to translation by the rational two-torsion point,
a duplication preimage. All maps in the proof are explicit rational formulas. -/
theorem exists_duplication_preimage (u v : ℚ) (hu : u ≠ 0)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) :
    ∃ x y : ℚ, x ≠ 0 ∧ y ^ 2 = x * (x ^ 2 + 9 * x + 27) ∧
      (duplication x = u ∨ duplication x = 27 / u) := by
  rcases squareclasses_positive u v hu h with ⟨s, hs⟩ | ⟨s, hs⟩
  · obtain ⟨x, y, hx, hy, he⟩ := lift_square_to_double u v s hu h hs
    exact ⟨x, y, hx, hy, Or.inl he⟩
  · have hs0 : s ≠ 0 := by intro hz; simp [hz] at hs; exact hu hs
    have hu' : 27 / u ≠ 0 := div_ne_zero (by norm_num) hu
    have hv' : (-27 * v / u ^ 2) ^ 2 =
        (27 / u) * ((27 / u) ^ 2 + 9 * (27 / u) + 27) :=
      translate_curve 9 27 u v hu h
    have hs' : 27 / u = (3 / s) ^ 2 := by
      rw [hs]
      field_simp
      ring
    obtain ⟨x, y, hx, hy, he⟩ := lift_square_to_double (27 / u) (-27 * v / u ^ 2)
      (3 / s) hu' hv' hs'
    exact ⟨x, y, hx, hy, Or.inr he⟩

/-- Infinite descent in the absolute two-adic valuation of the first coordinate. -/
theorem first_coordinate_zero (u v : ℚ)
    (h : v ^ 2 = u * (u ^ 2 + 9 * u + 27)) : u = 0 := by
  have impossible : ∀ m : ℕ, ∀ x y : ℚ, x ≠ 0 →
      y ^ 2 = x * (x ^ 2 + 9 * x + 27) →
      (padicValRat 2 x).natAbs = m → False := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro x y hx hy hm
      obtain ⟨a, b, ha, hb, he⟩ := exists_duplication_preimage x y hx hy
      have hval : (padicValRat 2 x).natAbs = (padicValRat 2 a).natAbs + 2 := by
        have hd := duplication_natAbs a b ha hb
        rcases he with he | he
        · rwa [he] at hd
        · rwa [he, valuation_twenty_seven_div x hx, Int.natAbs_neg] at hd
      exact ih (padicValRat 2 a).natAbs (by omega) a b ha hb rfl
  by_contra hu
  exact impossible _ u v hu h rfl

/-- The only affine rational point on this Mordell curve is `(3,0)`. -/
theorem mordell_twenty_seven (x y : ℚ) (h : y ^ 2 = x ^ 3 - 27) :
    x = 3 ∧ y = 0 := by
  have hx := first_coordinate_zero (x - 3) y (by nlinarith [h])
  constructor
  · linarith
  · have hx' : x = 3 := by linarith
    rw [hx'] at h
    nlinarith [sq_nonneg y]

/-- A rational arithmetic progression of cubes with nonzero middle term is constant. -/
theorem three_cubes_eq_of_middle_ne_zero (a b c : ℚ) (hb : b ≠ 0)
    (h : a ^ 3 + c ^ 3 = 2 * b ^ 3) : a = b ∧ b = c := by
  have hac : a + c ≠ 0 := by
    intro hz
    have hc : c = -a := by linarith
    rw [hc] at h
    have hb3 : b ^ 3 = 0 := by nlinarith [h]
    exact pow_ne_zero 3 hb hb3
  have hcurve : (9 * (c - a) / (a + c)) ^ 2 =
      (6 * b / (a + c)) ^ 3 - 27 := by
    field_simp
    linear_combination 108 * h
  obtain ⟨hX, hY⟩ := mordell_twenty_seven (6 * b / (a + c))
    (9 * (c - a) / (a + c)) hcurve
  have hX' := (div_eq_iff hac).mp hX
  have hY' := (div_eq_zero_iff.mp hY).resolve_right hac
  constructor <;> linarith

end Erdos672.CubicDescent
