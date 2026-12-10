import Submission.RankQuartic.Arithmetic
import Submission.RankQuartic.Group
import Submission.RankQuartic.Library.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
import Submission.RankQuartic.Library.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

/-! # Explicit halving and 2-torsion translations on the conductor-30 curve -/

namespace RankQuartic

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-- The integral model used for descent and for torsion integrality. -/
def curveZ : WeierstrassCurve ℤ := ⟨0, 37, 0, 160, 0⟩

/-- Its rational affine model. -/
abbrev curve : WeierstrassCurve.Affine ℚ := (curveZ.baseChange ℚ).toAffine

instance : curveZ.IsCharNeTwoNF := ⟨rfl, rfl⟩
instance : curve.IsCharNeTwoNF := ⟨rfl, rfl⟩

instance : curve.IsElliptic := by
  constructor
  norm_num [curve, curveZ, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    WeierstrassCurve.baseChange, WeierstrassCurve.map]

lemma equation_iff (x y : ℚ) : curve.Equation x y ↔ y ^ 2 = x * (x + 5) * (x + 32) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + 37 * x ^ 2 + 160 * x + 0 ↔ _
  constructor <;> intro h <;> nlinarith only [h]

lemma nonsingular_iff (x y : ℚ) : curve.Nonsingular x y ↔ y ^ 2 = x * (x + 5) * (x + 32) := by
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, equation_iff]

/-- A point whose three factors are squares is twice a rational point. -/
lemma half_of_three_squares {x y : ℚ} (h : curve.Nonsingular x y)
    (hx : IsSquare x) (h5 : IsSquare (x + 5)) (h32 : IsSquare (x + 32)) :
    ∃ Q : curve.Point, .some x y h = 2 • Q := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := h5
  obtain ⟨c, hc⟩ := h32
  apply (WeierstrassCurve.Affine.exists_eq_two_smul_iff h).mpr
  refine ⟨x + a * b + a * c + b * c, a + b + c,
    -a * b * c - x * (a + b + c), ?_⟩
  have hb' : b ^ 2 = a ^ 2 + 5 := by nlinarith only [ha, hb]
  have hc' : c ^ 2 = a ^ 2 + 32 := by nlinarith only [ha, hc]
  have hx' : x = a ^ 2 := by nlinarith only [ha]
  rw [hx']
  simp only [WeierstrassCurve.Affine.f]
  change _ = X ^ 3 + C 37 * X ^ 2 + C 160 * X + C 0 - _
  apply Polynomial.funext
  intro z
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_add]
  grobner

/-- The roots used to translate squareclasses. -/
def T0 : curve.Point := .some 0 0 ((nonsingular_iff 0 0).mpr (by norm_num))
def T5 : curve.Point := .some (-5) 0 ((nonsingular_iff (-5) 0).mpr (by norm_num))

lemma two_T0 : (2 : ℕ) • T0 = 0 := by
  rw [two_nsmul, T0]
  apply Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve, curveZ, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

lemma two_T5 : (2 : ℕ) • T5 = 0 := by
  rw [two_nsmul, T5]
  apply Point.add_self_of_Y_eq
  norm_num [WeierstrassCurve.Affine.negY, curve, curveZ, WeierstrassCurve.baseChange,
    WeierstrassCurve.map]

lemma x_add_T0 {x y : ℚ} (h : curve.Nonsingular x y) (hx : x ≠ 0) :
    (Point.some x y h + T0).xCoord = 160 / x := by
  rw [T0, Point.add_of_X_ne hx, Point.xCoord_some]
  rw [WeierstrassCurve.Affine.addX, slope_of_X_ne hx]
  change ((y - 0) / (x - 0)) ^ 2 + 0 * ((y - 0) / (x - 0)) - 37 - x - 0 = _
  have heq := (nonsingular_iff x y).mp h
  field_simp
  linear_combination x * heq

lemma x_add_T5 {x y : ℚ} (h : curve.Nonsingular x y) (hx : x ≠ -5) :
    (Point.some x y h + T5).xCoord = -5 * (x + 32) / (x + 5) := by
  rw [T5, Point.add_of_X_ne hx, Point.xCoord_some]
  rw [WeierstrassCurve.Affine.addX, slope_of_X_ne hx]
  have hx5 : x + 5 ≠ 0 := by exact fun hh => hx (by linarith)
  change ((y - 0) / (x - -5)) ^ 2 + 0 * ((y - 0) / (x - -5)) - 37 - x - -5 = _
  have heq := (nonsingular_iff x y).mp h
  field_simp
  linear_combination (x + 5) * heq

lemma half_of_positive_square_x {P : curve.Point} (hx : 0 < P.xCoord)
    (hs : IsSquare P.xCoord) : ∃ Q : curve.Point, P = 2 • Q := by
  cases P with
  | zero => norm_num [Point.xCoord] at hx
  | some x y h =>
    obtain ⟨h5, h32⟩ := positive_square_descent hx ((nonsingular_iff x y).mp h) hs
    exact half_of_three_squares h hs h5 h32

lemma descent_translate {P T : curve.Point} (hT : (2 : ℕ) • T = 0)
    (h : ∃ S Q : curve.Point, (2 : ℕ) • S = 0 ∧ P + T = S + 2 • Q) :
    ∃ S Q : curve.Point, (2 : ℕ) • S = 0 ∧ P = S + 2 • Q := by
  obtain ⟨S, Q, hS, hP⟩ := h
  refine ⟨S - T, Q, by rw [nsmul_sub, hS, hT, sub_self], ?_⟩
  calc P = (P + T) - T := (add_sub_cancel_right P T).symm
       _ = (S - T) + 2 • Q := by rw [hP]; abel

lemma descent_positive {P : curve.Point} (hx : 0 < P.xCoord) :
    ∃ T Q : curve.Point, (2 : ℕ) • T = 0 ∧ P = T + 2 • Q := by
  cases P with
  | zero => norm_num [Point.xCoord] at hx
  | some x y h =>
    have hx' : 0 < x := hx
    rcases positive_first_descent hx' ((nonsingular_iff x y).mp h) with hs | ⟨c, hc, hxc⟩
    · obtain ⟨Q, hQ⟩ := half_of_positive_square_x hx hs
      exact ⟨0, Q, by simp, by simpa using hQ⟩
    · have hcoord := x_add_T0 h hx'.ne'
      have hpos : 0 < (Point.some x y h + T0).xCoord := by
        rw [hcoord]; positivity
      have hs : IsSquare (Point.some x y h + T0).xCoord := by
        rw [hcoord, hxc]
        refine ⟨4 / c, ?_⟩
        field_simp
        ring
      obtain ⟨Q, hQ⟩ := half_of_positive_square_x hpos hs
      exact descent_translate two_T0 ⟨0, Q, by simp, by simpa using hQ⟩

lemma negative_x_range {x y : ℚ} (hx : x ≤ 0) (hy : y ≠ 0)
    (heq : y ^ 2 = x * (x + 5) * (x + 32)) : -32 < x ∧ x < -5 := by
  have hpos : 0 < x * ((x + 5) * (x + 32)) := by
    calc 0 < y ^ 2 := sq_pos_of_ne_zero hy
         _ = x * ((x + 5) * (x + 32)) := by rw [heq]; ring
  rcases mul_pos_iff.mp hpos with ⟨hxp, _⟩ | ⟨_, hpair⟩
  · linarith
  · rcases mul_neg_iff.mp hpair with ⟨h5, h32⟩ | ⟨h5, h32⟩ <;> constructor <;> linarith

/-- Every rational point is a double plus a point killed by two. -/
theorem curve_twoDescent : TwoDescent curve.Point := by
  intro P
  cases P with
  | zero => exact ⟨0, 0, by simp, by change (0 : curve.Point) = 0 + 2 • 0; simp⟩
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      refine ⟨Point.some x 0 h, 0, ?_, by simp⟩
      rw [two_nsmul]
      apply Point.add_self_of_Y_eq
      norm_num [WeierstrassCurve.Affine.negY, curve, curveZ, WeierstrassCurve.baseChange,
        WeierstrassCurve.map]
    · by_cases hx : 0 < x
      · exact descent_positive hx
      · have hr := negative_x_range (le_of_not_gt hx) hy ((nonsingular_iff x y).mp h)
        have hcoord := x_add_T5 h (by linarith : x ≠ -5)
        have hpos : 0 < (Point.some x y h + T5).xCoord := by
          rw [hcoord]
          exact div_pos_of_neg_of_neg
            (mul_neg_of_neg_of_pos (by norm_num) (by linarith)) (by linarith)
        exact descent_translate two_T5 (descent_positive hpos)

end RankQuartic
