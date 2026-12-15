import Submission.Erdos672FourCubicPartial

/-!
# Interior deletion is not an endpoint deletion

A positive primitive progression can have a cube product after either one
of its *interior* terms is deleted.  Scaling then gives positive (necessarily
nonprimitive) four-term progressions whose full product and the deleted
interior term are both cubes.  These examples explain why the gcd-free
three-term AP product theorem cannot simply be applied to an interior
factor of a length-four progression.  They do not resolve the primitive
four-term problem.
-/

namespace Erdos672FourCubicInteriorDeletion
open Erdos672FourCubicPartial

/-- If the product of the terms other than the second is a cube, then
scaling by the square of that second term makes both it and the full
four-term product cubes.  The identity works in any commutative ring. -/
theorem scale_at_second {R : Type*} [CommRing R] (n d q : R)
    (h : n*(n+2*d)*(n+3*d)=q^3) :
    let s := n+d
    let N := n*s^2
    let D := d*s^2
    N+D=s^3 ∧ N*(N+D)*(N+2*D)*(N+3*D)=(q*s^3)^3 := by
  dsimp
  constructor
  · ring
  · calc
      _ = (n*(n+2*d)*(n+3*d))*(n+d)^9 := by ring
      _ = _ := by rw [h]; ring

/-- The analogous identity for the third term. -/
theorem scale_at_third {R : Type*} [CommRing R] (n d q : R)
    (h : n*(n+d)*(n+3*d)=q^3) :
    let s := n+2*d
    let N := n*s^2
    let D := d*s^2
    N+2*D=s^3 ∧ N*(N+D)*(N+2*D)*(N+3*D)=(q*s^3)^3 := by
  dsimp
  constructor
  · ring
  · calc
      _ = (n*(n+d)*(n+3*d))*(n+2*d)^9 := by ring
      _ = _ := by rw [h]; ring

/-- Deleting the second term of this *primitive* positive progression
leaves `18*256*375 = 120³`. -/
theorem primitive_second_deletion_witness :
    0 < (18 : ℕ) ∧ 0 < (119 : ℕ) ∧ Nat.Coprime 18 119 ∧
      18*(18+2*119)*(18+3*119)=120^3 := by
  norm_num [Nat.Coprime]

/-- Deleting the third term of `(1,2,3,4)` leaves `1*2*4 = 2³`. -/
theorem primitive_third_deletion_witness :
    0 < (1 : ℕ) ∧ 0 < (1 : ℕ) ∧ Nat.Coprime 1 1 ∧
      1*(1+1)*(1+3*1)=2^3 := by
  norm_num

/-- An explicit positive cube-product progression with a cube second term.
Its initial term and step are not coprime. -/
theorem nonprimitive_second_cube_witness :
    ∃ n d q t : ℕ, 0<n ∧ 0<d ∧ ¬ n.Coprime d ∧
      n+d=t^3 ∧ product4 n d=q^3 := by
  refine ⟨18*137^2, 119*137^2, 120*137^3, 137, ?_⟩
  norm_num [product4, Nat.Coprime]

/-- The small progression `(9,18,27,36)` has a cube product and a cube
third term.  It too is nonprimitive. -/
theorem nonprimitive_third_cube_witness :
    ∃ n d q t : ℕ, 0<n ∧ 0<d ∧ ¬ n.Coprime d ∧
      n+2*d=t^3 ∧ product4 n d=q^3 := by
  refine ⟨9,9,54,3,?_⟩
  norm_num [product4, Nat.Coprime]

/-- There are infinitely many positive such progressions for the third
interior term: scale `(9,18,27,36)` by a positive cube. -/
theorem third_cube_family (t : ℕ) (ht : 0 < t) :
    0 < 9*t^3 ∧
    (9*t^3)+2*(9*t^3)=(3*t)^3 ∧
    product4 (9*t^3) (9*t^3)=(54*t^4)^3 := by
  constructor
  · positivity
  constructor
  · ring
  · simp only [product4]
    ring

#print axioms scale_at_second
#print axioms scale_at_third
#print axioms primitive_second_deletion_witness
#print axioms primitive_third_deletion_witness
#print axioms nonprimitive_second_cube_witness
#print axioms nonprimitive_third_cube_witness
#print axioms third_cube_family
end Erdos672FourCubicInteriorDeletion
