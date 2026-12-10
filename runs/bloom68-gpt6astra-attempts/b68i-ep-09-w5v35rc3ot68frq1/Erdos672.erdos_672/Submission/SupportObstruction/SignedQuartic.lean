import Submission.RankQuartic

/-!
# The quartic obstruction for differences of either sign

The completed rank computation excludes every rational point with
`0 < x < 40`, except for the abscissa `4`. This extends the quartic
obstruction to integer progressions with either sign of the difference.
No coprimality or perfect-power-product assumption is used here.
-/

namespace RankQuartic

open WeierstrassCurve WeierstrassCurve.Affine

/-- The only possible abscissa strictly between `0` and `40` is `4`. -/
theorem no_point_pos_lt_forty_ne_four {x y : ℚ}
    (heq : y ^ 2 = x * (x + 5) * (x + 32))
    (hx : 0 < x) (hx' : x < 40) (hx4 : x ≠ 4) : False := by
  let := finite_points
  have hns := (nonsingular_iff x y).mpr heq
  have htor : IsOfFinAddOrder (Point.some x y hns) := isOfFinAddOrder_of_finite _
  obtain ⟨⟨a, ha⟩, _⟩ := WeierstrassCurve.isInteger_of_torsion hns htor
  have ha' : (a : ℚ) = x := by simpa using ha
  have ha0 : 0 < a := by exact_mod_cast (ha' ▸ hx)
  have ha40 : a < 40 := by exact_mod_cast (ha' ▸ hx')
  have ha4 : a ≠ 4 := by exact_mod_cast (ha' ▸ hx4)
  have hs : IsSquare (a * (a + 5) * (a + 32)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y, ?_⟩
    push_cast
    rw [ha']
    nlinarith only [heq]
  interval_cases a <;> norm_num at hs
  exact ha4 rfl

/-- The quartic at indices `1,2,5,10` is not a square for a nonconstant
integer progression whose anchor and tenth term are positive.
In particular, negative differences (reflected quartets) are allowed. -/
theorem integer_quartic_ne_square {N D q : ℤ}
    (hN : 0 < N) (hD : D ≠ 0) (hLast : 0 < N + 10 * D) :
    (N + D) * (N + 2 * D) * (N + 5 * D) * (N + 10 * D) ≠ q ^ 2 := by
  intro heq
  have hNQ : (0 : ℚ) < N := by exact_mod_cast hN
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hLastQ : (0 : ℚ) < (N : ℚ) + 10 * D := by exact_mod_cast hLast
  have hND : (0 : ℚ) < (N : ℚ) + D := by linarith only [hNQ, hLastQ]
  have heqQ : ((N : ℚ) + D) * (N + 2 * D) * (N + 5 * D) * (N + 10 * D) =
      (q : ℚ) ^ 2 := by exact_mod_cast heq
  apply no_point_pos_lt_forty_ne_four
    (x := 4 + 36 * (D : ℚ) / ((N : ℚ) + D))
    (y := 36 * (q : ℚ) / ((N : ℚ) + D) ^ 2)
  · field_simp
    linear_combination -1296 * heqQ
  · have hx : 4 + 36 * (D : ℚ) / ((N : ℚ) + D) =
        4 * ((N : ℚ) + 10 * D) / ((N : ℚ) + D) := by
      field_simp
      ring
    rw [hx]
    positivity
  · have ht : 36 * (D : ℚ) / ((N : ℚ) + D) < 36 := by
      apply (div_lt_iff₀ hND).mpr
      linarith only [hNQ]
    linarith only [ht]
  · intro hx
    have hz : 36 * (D : ℚ) / ((N : ℚ) + D) = 0 := by linarith only [hx]
    have := (div_eq_zero_iff).mp hz
    rcases this with h | h
    · exact hDQ (by linarith only [h])
    · exact hND.ne' h

/-- The signed integer quartic obstruction without a chosen square root. -/
theorem integer_quartic_not_isSquare {N D : ℤ}
    (hN : 0 < N) (hD : D ≠ 0) (hLast : 0 < N + 10 * D) :
    ¬ IsSquare ((N + D) * (N + 2 * D) * (N + 5 * D) * (N + 10 * D)) := by
  rintro ⟨q, hq⟩
  exact integer_quartic_ne_square hN hD hLast (by simpa [sq] using hq)

end RankQuartic
