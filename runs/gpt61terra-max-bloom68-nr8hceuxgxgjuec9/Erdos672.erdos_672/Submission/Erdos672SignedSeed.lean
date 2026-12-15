import Submission.ConcordantDescent
import Mathlib.Tactic

/-!
# Signed eight-index obstruction

The eight-index seed has nonsquare nonzero product for every nondegenerate
rational AP, even when terms have mixed signs.  This is a partial result and
does not prove the Erdős 672 specification.
-/

set_option maxHeartbeats 3000000

namespace SignedSeed

/-- Any nondegenerate nonzero rational four-AP with square product is centered at zero. -/
theorem four_ap_square_center {A D Y : ℚ} (hA : A ≠ 0) (hD : D ≠ 0)
    (hY : Y ≠ 0) (h : A*(A+D)*(A+2*D)*(A+3*D)=Y^2) :
    2*A+3*D=0 := by
  let X : ℚ := 2+6*D/A
  let Z : ℚ := 6*Y/A^2
  have hZ : Z ≠ 0 := by
    dsimp [Z]
    exact div_ne_zero (mul_ne_zero (by norm_num) hY) (pow_ne_zero _ hA)
  have hc : Z^2=X*(X+1)*(X+4) := by
    dsimp [X,Z]
    field_simp
    nlinarith [h]
  have hp := (ConcordantDescent.euler_curve_rational_points_iff X Z).mp hc
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
  have hx : X=-2 ∨ X=2 := by
    rcases hp with hp | hp | hp | hp | hp | hp | hp
    all_goals simp_all
  rcases hx with hx | hx
  · dsimp [X] at hx
    field_simp at hx
    linarith
  · dsimp [X] at hx
    field_simp at hx
    have : D = 0 := by linarith
    exact (hD this).elim

lemma no_rational_root_4321 : ¬ IsSquare (4321 : ℚ) := by
  norm_num

/-- The grouped eight-seed product cannot be a nonzero rational square,
    without any positivity requirement on the original progression. -/
theorem signed_eight_not_square {x v y : ℚ}
    (hx : x ≠ 0) (hv : v ≠ 0) (hy : y ≠ 0) :
    ((x+28*v)*(x+36*v))*((x+21*v)*(x+48*v))*
      ((x+18*v)*(x+56*v))*((x+16*v)*(x+63*v)) ≠ y^2 := by
  intro h
  let A : ℚ := (x+28*v)*(x+36*v)
  let D : ℚ := 5*x*v
  have hprod : A*(A+D)*(A+2*D)*(A+3*D)=y^2 := by
    dsimp [A,D]
    nlinarith [h]
  have hA : A ≠ 0 := by
    intro ha
    rw [ha] at hprod
    simp at hprod
    exact hy (sq_eq_zero_iff.mp hprod.symm)
  have hD : D ≠ 0 := by dsimp [D]; exact mul_ne_zero (mul_ne_zero (by norm_num) hx) hv
  have hc := four_ap_square_center hA hD hy hprod
  dsimp [A,D] at hc
  have hdisc : (4*x+143*v)^2 = (4321 : ℚ)*v^2 := by nlinarith [hc]
  apply no_rational_root_4321
  use (4*x+143*v)/v
  field_simp
  nlinarith [hdisc]

/-- Equivalently, any square seed product in a nondegenerate signed AP is zero. -/
theorem signed_eight_square_only_zero {x v y : ℚ}
    (hx : x ≠ 0) (hv : v ≠ 0)
    (h : ((x+28*v)*(x+36*v))*((x+21*v)*(x+48*v))*
      ((x+18*v)*(x+56*v))*((x+16*v)*(x+63*v)) = y^2) : y = 0 := by
  by_contra hy
  exact signed_eight_not_square hx hv hy h

#print axioms four_ap_square_center
#print axioms signed_eight_not_square
#print axioms signed_eight_square_only_zero
end SignedSeed
