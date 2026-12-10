import Submission.Proof.PacketCurveQuartic

/-! # Recovering the poles from the complete unlabelled branch set
The tests do not prescribe a permutation or distinguish a pole of one pin
from a zero of the other. We compare the monic branch quartics instead. -/
namespace Audit104.PacketCurve
noncomputable section
open ChordDivisor PacketPlane IntermediateField Finset
open scoped Classical
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {P Z : IntermediateField k Ω}

namespace Branch
variable {L F : Type*} [Field L] [Field F] [Algebra k L] {a b l e : L} (B : Branch k a b l e)

theorem numerator (j : L →+* F) (t : F) :
    (t-j B.u)*(t-j B.v)=(t-j a)*(t-j b)+(1-j l)*j b*t+j e := by
  have s := congrArg j B.sum; have p := congrArg j B.prod
  simp only [map_add,map_mul] at s p; linear_combination p - t*s

end Branch

/-- A presentation retaining exactly the square factors needed to pass from
actual chord roots to the squarefree quartic. -/
def Represents {a b l e : P} (B : Branch k a b l e) (t : Z) (f : ↥(P⊔Z)) :=
  f*(factor t a * factor t b)^2 = -(∏ v ∈ B.loc, factor t v)

theorem read_quartic [IsAlgClosed k] [IsAlgClosed P] [IsAlgClosed Z] [IsAlgClosed Ω] [CharZero k]
    {a b x y l e : P} (B : Branch k a b l e) (C : Branch k x y l e) {t : Z}
    (ht : Transcendental k t) (ind : PairFree P Z) {f g : ↥(P⊔Z)} (fb : Represents B t f) (gc : Represents C t g)
    (sq : IsSquare (f/g)) (z : P) :
    (z-a)*(z-b)*(z^2-(a+l*b)*z+(a*b+e))=(z-x)*(z-y)*(z^2-(x+l*y)*z+(x*y+e)) := by
  have eq : B.loc=C.loc := by
    apply same_locations ht ind B.trans C.trans
    have u := congrArg Neg.neg fb; have v := congrArg Neg.neg gc
    simp only [neg_neg] at u v
    rw [← u,← v,neg_div_neg_eq,mul_div_mul_comm,← div_pow]; exact sq.mul ⟨_,pow_two _⟩
  rw [← B.eval_product,← C.eval_product,eq]

private theorem coefficients {F : Type*} [Field F] [CharZero F] {a b x y l e : F}
    (matchQ : ∀ z : F, (z-a)*(z-b)*(z^2-(a+l*b)*z+(a*b+e))=(z-x)*(z-y)*(z^2-(x+l*y)*z+(x*y+e))) :
    (a+b+(a+l*b)=x+y+(x+l*y)) ∧
    (a*b+(a*b+e)+(a+b)*(a+l*b)=x*y+(x*y+e)+(x+y)*(x+l*y)) ∧
    ((a+b)*(a*b+e)+(a+l*b)*(a*b)=(x+y)*(x*y+e)+(x+l*y)*(x*y)) := by
  have sum : a+b+(a+l*b)=x+y+(x+l*y) := by
    linear_combination (-matchQ 2 + 3*matchQ 1 - 3*matchQ 0 + matchQ (-1)) / 6
  refine ⟨sum,?_,?_⟩
  · linear_combination (matchQ 1 + matchQ (-1) - 2*matchQ 0) / 2
  · linear_combination (matchQ (-1) - matchQ 1)/2 - sum

/-- The line leaves only the swap of its two original poles. -/
theorem line_read {F : Type*} [Field F] [CharZero F] {a b x y e : F}
    (q : ∀ z : F, (z-a)*(z-b)*(z^2-(a+1*b)*z+(a*b+e))=(z-x)*(z-y)*(z^2-(x+1*y)*z+(x*y+e))) :
    x=a ∨ x=b := by
  obtain ⟨h,m,_⟩ := coefficients q
  simp only [one_mul] at h m
  have s : a+b=x+y := by linear_combination h/2
  have p : a*b=x*y := by linear_combination (m-(a+b+x+y)*s)/2
  have zero : (x-a)*(x-b)=0 := by linear_combination p-x*s
  exact (mul_eq_zero.mp zero).imp sub_eq_zero.mp sub_eq_zero.mp

/-- On a circle the coefficient of degree one recovers the pole product;
the gap between the two quadratic sums recovers the second pole up to sign.
The negative sign would reverse the nonzero cubic coefficient. -/
theorem circle_read {F : Type*} [Field F] [CharZero F] {a b x y l : F} (ln : l≠1) (bn : b≠0)
    (nonzero : a+b+(a+l*b)≠0)
    (q : ∀ z : F, (z-a)*(z-b)*(z^2-(a+l*b)*z+(a*b+0))=(z-x)*(z-y)*(z^2-(x+l*y)*z+(x*y+0))) : x=a := by
  obtain ⟨h,m,n⟩ := coefficients q
  simp only [add_zero] at m n
  have p : a*b=x*y := by apply mul_left_cancel₀ nonzero; linear_combination n - x*y*h
  have sq : ((1-l)*b)^2=((1-l)*y)^2 := by
    linear_combination (a+b+(a+l*b)+(x+y+(x+l*y)))*h - 4*m + 8*p
  have ln' : 1-l≠0 := sub_ne_zero.mpr ln.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with eq|eq
  · have by' := mul_left_cancel₀ ln' eq; rw [← by'] at p; exact (mul_right_cancel₀ bn p).symm
  · rw [← mul_neg] at eq; have neg := mul_left_cancel₀ ln' eq
    have neg' : y = -b := by linear_combination neg
    rw [neg'] at p h
    have xa : x = -a := by apply mul_right_cancel₀ bn; linear_combination p
    exact (nonzero (by rw [xa] at h; linear_combination h/2)).elim

end
end Audit104.PacketCurve
