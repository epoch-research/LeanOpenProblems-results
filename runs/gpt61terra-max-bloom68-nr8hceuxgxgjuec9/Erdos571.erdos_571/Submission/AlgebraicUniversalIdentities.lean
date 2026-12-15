import Mathlib

/-!
  Algebraic identities used in E571_algebraic_universal_new.md.
  This file does not prove the graph constructions or any Turán upper bound.
  All statements below are universal polynomial identities (and an elementary
  three-root lemma); `ring` checks them in the kernel.
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace E571AlgebraicUniversal

variable {K : Type*} [CommRing K]

/-- The quadratic equation for middle parameters in the odd-characteristic
    4-path incidence construction. -/
theorem cubicPathIdentity (a b v u w : K) :
    let d := (v-a)*u + (b-v)*w
    let e := (v^2-a^2)*u + (b^2-v^2)*w
    let f := (v-a)*u^2 + (b-v)*w^2
    let s := b-a
    let x := v-a
    (d^2-s*f)*x*(x-s) = (d*s-(e-2*a*d))^2 := by
  dsimp
  ring

/-- The leading quadratic coefficient is nonzero for a genuine path over a field. -/
theorem weightedVarianceIdentity (s x u w : K) :
    s*(x*u^2 + (s-x)*w^2) - (x*u + (s-x)*w)^2
      = x*(s-x)*(u-w)^2 := by
  ring

/-- Equations obtained from the five-path tensor construction after eliminating
    the second moment parameters. -/
theorem tensorEliminantsVanish (b c r s : K) :
    let a := (b-c)*s - b*r
    let bb := (b^2-c^2)*s - b^2*r
    let cc := (b-c)*s^2 - b*r^2
    let dd := (b^2-c^2)*s^2 - b^2*r^2
    let x := bb-b*a
    let y := c*a-bb
    x^2+c*(c-b)*(dd-b*cc)=0 ∧
      (-2*b*x-c*y)*y-b*c*(c-b)*(c*cc-dd)=0 := by
  dsimp
  constructor <;> ring

/-- First polynomial-division identity behind the 5-path fibre bound. -/
theorem tensorRemainderIdentity (a bb cc dd b c : K) :
    let x := bb-b*a
    let y := c*a-bb
    let f := x^2+c*(c-b)*(dd-b*cc)
    let g := (-2*b*x-c*y)*y-b*c*(c-b)*(c*cc-dd)
    let l := b*(a^3+a*dd-2*bb*cc)+bb*(dd-a^2)
    let k := b^2*(a^3-a*dd+2*bb*cc)+b*(-3*a^2*bb-bb*dd)+2*a*bb^2
    let q := a^2*b+a^2*c-2*a*bb+cc*b*c-dd*b
    (cc*b-dd)*g = q*f-(a*b-bb)*(c*l+k) := by
  dsimp
  ring

/-- A denominator-free certificate for the degree-two eliminant. -/
theorem tensorEliminantCertificate (a bb cc dd b : K) :
    let x := bb-b*a
    let l := b*(a^3+a*dd-2*bb*cc)+bb*(dd-a^2)
    let k := b^2*(a^3-a*dd+2*bb*cc)+b*(-3*a^2*bb-bb*dd)+2*a*bb^2
    let r := 2*cc*(a^3-a*dd+2*bb*cc)*b^2 +
      (-a^5-4*a^3*dd+a*dd^2-4*bb*cc*dd)*b + bb*(a^2+dd)^2
    (dd-b*cc)*k^2+b*(dd-b*cc)*k*l+x^2*l^2 = -(a*b-bb)^3*r := by
  dsimp
  ring

/-- The second resultant is a small determinant, again checked by `ring`. -/
theorem tensorSecondResultant (a bb cc dd : K) :
    let l1 := a^3+a*dd-2*bb*cc
    let l0 := bb*(dd-a^2)
    let k2 := a^3-a*dd+2*bb*cc
    let k1 := -3*a^2*bb-bb*dd
    let k0 := 2*a*bb^2
    k2*l0^2-k1*l0*l1+k0*l1^2 = 8*a*bb^2*(a*dd-bb*cc)^2 := by
  dsimp
  ring

section FieldFacts
variable {F : Type*} [Field F]

/-- A nonzero quadratic over a field cannot have three distinct roots. -/
theorem quadratic_three_roots_impossible (a b c x y z : F)
    (ha : a ≠ 0) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0)
    (hz : a*z^2+b*z+c=0) : False := by
  have hxyprod : (x-y)*(a*(x+y)+b)=0 := by
    calc
      (x-y)*(a*(x+y)+b) = (a*x^2+b*x+c)-(a*y^2+b*y+c) := by ring
      _ = 0 := by rw [hx,hy]; ring
  have hyzprod : (y-z)*(a*(y+z)+b)=0 := by
    calc
      (y-z)*(a*(y+z)+b) = (a*y^2+b*y+c)-(a*z^2+b*z+c) := by ring
      _ = 0 := by rw [hy,hz]; ring
  have hxy' : a*(x+y)+b=0 := (mul_eq_zero.mp hxyprod).resolve_left (sub_ne_zero.mpr hxy)
  have hyz' : a*(y+z)+b=0 := (mul_eq_zero.mp hyzprod).resolve_left (sub_ne_zero.mpr hyz)
  have haz : a*(x-z)=0 := by linear_combination hxy'-hyz'
  exact (mul_ne_zero ha (sub_ne_zero.mpr hxz)) haz

end FieldFacts
end E571AlgebraicUniversal

#print axioms E571AlgebraicUniversal.cubicPathIdentity
#print axioms E571AlgebraicUniversal.weightedVarianceIdentity
#print axioms E571AlgebraicUniversal.tensorEliminantsVanish
#print axioms E571AlgebraicUniversal.tensorRemainderIdentity
#print axioms E571AlgebraicUniversal.tensorEliminantCertificate
#print axioms E571AlgebraicUniversal.tensorSecondResultant
#print axioms E571AlgebraicUniversal.quadratic_three_roots_impossible
