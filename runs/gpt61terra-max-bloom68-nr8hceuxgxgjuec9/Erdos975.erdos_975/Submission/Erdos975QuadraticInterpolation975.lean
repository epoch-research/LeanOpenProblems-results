import Mathlib

/-!
A finite interpolation identity used when analyzing a split cubic local
factor.  This file proves only elementary ring identities and unit-cancellation
statements; it does not assert an asymptotic divisor sum.
-/

namespace Erdos975QuadraticInterpolation975

variable {R : Type*} [CommRing R]

def quadratic (u v h t : R) : R := u + v * t + h * t ^ 2

/-- Clearing the Lagrange denominator gives a polynomial identity valid even
    over a ring with zero divisors. -/
theorem quadratic_interpolation_identity (u v h x y z : R) :
    (x - y) * (quadratic u v h z - h * (z - x) * (z - y)) =
      (z - y) * quadratic u v h x + (x - z) * quadratic u v h y := by
  unfold quadratic
  ring

/-- If two values vanish and their difference is a unit, the third value is
    exactly the leading coefficient times the product of the two gaps. -/
theorem third_value_of_two_roots (u v h x y z : R)
    (hxy : IsUnit (x - y)) (hx : quadratic u v h x = 0)
    (hy : quadratic u v h y = 0) :
    quadratic u v h z = h * (z - x) * (z - y) := by
  have hz := quadratic_interpolation_identity u v h x y z
  rw [hx, hy, mul_zero, mul_zero, add_zero] at hz
  have hz' : (x - y) * (quadratic u v h z - h * (z - x) * (z - y)) =
      (x - y) * 0 := by simpa using hz
  exact sub_eq_zero.mp (hxy.mul_left_cancel hz')

/-- When all three gaps are units, simultaneous vanishing at the three points
    forces and is forced by vanishing of the quadratic coefficient. -/
theorem three_values_iff_leading_zero (u v h x y z : R)
    (hxy : IsUnit (x - y)) (hzx : IsUnit (z - x))
    (hzy : IsUnit (z - y)) (hx : quadratic u v h x = 0)
    (hy : quadratic u v h y = 0) :
    quadratic u v h z = 0 ↔ h = 0 := by
  rw [third_value_of_two_roots u v h x y z hxy hx hy]
  constructor
  · intro hz
    have hu : IsUnit ((z - x) * (z - y)) := hzx.mul hzy
    have hz' : ((z - x) * (z - y)) * h = ((z - x) * (z - y)) * 0 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hz
    exact hu.mul_left_cancel hz'
  · intro hh
    simp [hh]

/-- A quadratic that vanishes at three pairwise unit-separated points has
    vanishing quadratic and linear coefficients, even in a ring with zero
    divisors. -/
theorem three_roots_force_coefficients_zero (u v h x y z : R)
    (hxy : IsUnit (x - y)) (hzx : IsUnit (z - x))
    (hzy : IsUnit (z - y)) (hx : quadratic u v h x = 0)
    (hy : quadratic u v h y = 0) (hz : quadratic u v h z = 0) :
    h = 0 ∧ v = 0 := by
  have hh : h = 0 :=
    (three_values_iff_leading_zero u v h x y z hxy hzx hzy hx hy).mp hz
  rw [hh] at hx hy
  have hd : (x - y) * v = 0 := by
    calc
      (x - y) * v = quadratic u v 0 x - quadratic u v 0 y := by
        unfold quadratic
        ring
      _ = 0 := by rw [hx, hy]; simp
  have hd' : (x - y) * v = (x - y) * 0 := by simpa using hd
  exact ⟨hh, hxy.mul_left_cancel hd'⟩

/-- The affine coefficient constraint `linear + t * quadratic = -1`
    prevents simultaneous vanishing at three unit-separated roots. -/
theorem affine_normal_no_three_roots [Nontrivial R] (u t v x y z : R)
    (hxy : IsUnit (x - y)) (hzx : IsUnit (z - x))
    (hzy : IsUnit (z - y)) :
    ¬ (quadratic u (-1 - t * v) v x = 0 ∧
       quadratic u (-1 - t * v) v y = 0 ∧
       quadratic u (-1 - t * v) v z = 0) := by
  rintro ⟨hx, hy, hz⟩
  obtain ⟨hv, hl⟩ := three_roots_force_coefficients_zero
    u (-1 - t * v) v x y z hxy hzx hzy hx hy hz
  rw [hv] at hl
  simp at hl

#print axioms quadratic_interpolation_identity
#print axioms third_value_of_two_roots
#print axioms three_values_iff_leading_zero
#print axioms three_roots_force_coefficients_zero
#print axioms affine_normal_no_three_roots

end Erdos975QuadraticInterpolation975
