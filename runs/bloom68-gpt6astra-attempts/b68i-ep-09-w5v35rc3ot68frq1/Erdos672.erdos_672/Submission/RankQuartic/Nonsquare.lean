import Submission.RankQuartic.Curve
import Submission.RankQuartic.Library.AlgebraicGeometry.EllipticCurve.MordellWeil.NaiveHeight
import Submission.RankQuartic.Library.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz

/-!
# The positive quartic with indices 1, 2, 5, 10 is not a square

This is an individual quartic obstruction, not the full Erdős 672 conjecture.
The explicit descent in `Curve` and the Northcott height imply that the
rational point group is finite. Nagell–Lutz makes its coordinates integral;
a finite integer check excludes the open interval `4 < x < 40`.
-/

namespace RankQuartic

open WeierstrassCurve WeierstrassCurve.Affine

/-- The explicit descent, combined with the proved height machinery, gives
finiteness of the rational point group. -/
theorem finite_points : Finite curve.Point := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.Affine.approx_parallelogram_law curve
  apply finite_of_height_twoDescent (h := Point.naiveHeight) ?_ hC curve_twoDescent
  intro P
  rw [Point.naiveHeight_eq_logHeight]
  positivity

/-- The open interval coming from positive quartic arguments has no point. -/
theorem no_point_open_interval {x y : ℚ}
    (heq : y ^ 2 = x * (x + 5) * (x + 32)) (hx : 4 < x) (hx' : x < 40) : False := by
  let := finite_points
  have hns := (nonsingular_iff x y).mpr heq
  have htor : IsOfFinAddOrder (Point.some x y hns) := isOfFinAddOrder_of_finite _
  obtain ⟨⟨a, ha⟩, _⟩ := WeierstrassCurve.isInteger_of_torsion hns htor
  have ha' : (a : ℚ) = x := by simpa using ha
  have ha4 : 4 < a := by exact_mod_cast (ha' ▸ hx)
  have ha40 : a < 40 := by exact_mod_cast (ha' ▸ hx')
  have hs : IsSquare (a * (a + 5) * (a + 32)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine ⟨y, ?_⟩
    push_cast
    rw [ha']
    nlinarith only [heq]
  interval_cases a <;> norm_num at hs

/-- For positive natural `n,d`, the product at indices `1,2,5,10` is not a
square. There is no coprimality assumption, and no assumption on `q` is needed. -/
theorem positive_quartic_ne_square {n d q : ℕ} (hn : 0 < n) (hd : 0 < d) :
    (n + d) * (n + 2 * d) * (n + 5 * d) * (n + 10 * d) ≠ q ^ 2 := by
  intro heq
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  have hnd : (0 : ℚ) < (n : ℚ) + d := by positivity
  have heqQ : ((n : ℚ) + d) * (n + 2 * d) * (n + 5 * d) * (n + 10 * d) = (q : ℚ) ^ 2 := by
    exact_mod_cast heq
  apply no_point_open_interval
    (x := 4 + 36 * (d : ℚ) / ((n : ℚ) + d))
    (y := 36 * (q : ℚ) / ((n : ℚ) + d) ^ 2)
  · field_simp
    linear_combination -1296 * heqQ
  · have hp : (0 : ℚ) < 36 * (d : ℚ) / ((n : ℚ) + d) := by positivity
    linarith
  · have ht : 36 * (d : ℚ) / ((n : ℚ) + d) < 36 := by
      apply (div_lt_iff₀ hnd).mpr
      nlinarith only [hnQ]
    linarith

/-- The same obstruction stated without choosing a square root. -/
theorem positive_quartic_not_isSquare {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ¬IsSquare ((n + d) * (n + 2 * d) * (n + 5 * d) * (n + 10 * d)) := by
  rintro ⟨q, hq⟩
  exact positive_quartic_ne_square hn hd (by simpa [sq] using hq)

end RankQuartic
