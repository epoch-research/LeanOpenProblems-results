import Submission.Erdos672FourCubicQuotient
import Submission.Erdos672FourCubicSUnitBarrier
/-!
# An alternating-pair genus-two quotient

Pairing the first and third AP terms against the second and fourth gives
`v² = 9u⁶ - 24u³ + 64`.  The rational function `u=ac/(be)` lies in
`0 < 3u³ < 8` for a positive increasing mixed profile.  The quotient map is
not injective on arithmetic progressions: `u=1` comes from both a signed
mixed-profile point and the positive AP `(1,2,3,4)`, the latter not lifting
to the mixed cube profile.  Thus merely excluding signed points or checking
this real interval cannot solve the problem.

Over a cubic extension with `3α³=8`, the displayed sextic maps to
`Y²=X³+9X²+6X+1`.  These are checked algebraic identities, not a rank or
point classification or a proof of the missing k=4 cubic theorem.
-/
namespace Erdos672FourCubicAlternatingQuotient

/-- A positive mixed profile gives a point on the alternating-pair sextic.
The chosen parameter is `a*c/(b*e)` and the range alone is insufficient. -/
theorem mixed_to_alternating_quotient (n d a b c e : ℚ)
    (hn : 0<n) (hd : 0<d)
    (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h2 : n+2*d=c^3) (h3 : n+3*d=6*e^3) :
    ∃ v : ℚ, 0<a*c/(b*e) ∧ 3*(a*c/(b*e))^3<8 ∧ 0<v ∧
      v^2=9*(a*c/(b*e))^6-24*(a*c/(b*e))^3+64 := by
  have ha : 0 < a := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h0])
  have hb : 0 < b := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h1])
  have hc : 0 < c := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h2])
  have he : 0 < e := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h3])
  let u : ℚ := a*c/(b*e)
  let P : ℚ := (n+d)*(n+3*d)
  let v : ℚ := 8*(n^2+3*n*d+3*d^2)/P
  have hP : 0<P := by dsimp [P]; positivity
  have hu : 0<u := by dsimp [u]; positivity
  have hid : 3*u^3*P=8*n*(n+2*d) := by
    calc
      3*u^3*P = 3*u^3*(4*b^3)*(6*e^3) := by dsimp [P]; rw [h1,h3]; ring
      _ = 8*(9*a^3)*c^3 := by dsimp [u]; field_simp; ring
      _ = 8*n*(n+2*d) := by rw [←h2,←h0]
  have hdiff : 0 < P-n*(n+2*d) := by dsimp [P]; nlinarith [mul_pos hn hd, sq_pos_of_pos hd]
  have hbound : 3*u^3<8 := by
    have hh : 0<(8-3*u^3)*P := by nlinarith only [hid,hdiff]
    have := (mul_pos_iff_of_pos_right hP).mp hh
    linarith
  have hv : 0<v := by dsimp [v]; positivity
  have heq : v^2=9*u^6-24*u^3+64 := by
    dsimp [v]
    field_simp
    dsimp [P] at hid ⊢
    linear_combination -(3*u^3*((n+d)*(n+3*d))+8*n*(n+2*d)-8*((n+d)*(n+3*d)))*hid
  exact ⟨v,hu,hbound,hv,heq⟩

/-- The involute of the signed profile point lies inside the positive
interval, so positivity of the quotient interval alone cannot exclude it. -/
theorem signed_point_already_in_positive_interval :
    0<(1:ℚ) ∧ 3*(1:ℚ)^3<8 ∧ 0<(7:ℚ) ∧
      (7:ℚ)^2=9*(1:ℚ)^6-24*(1:ℚ)^3+64 := by norm_num

/-- The signed mixed profile has quotient parameter `1` and the chosen
sextic coordinate `-7`. -/
theorem signed_profile_maps_to_one_minus_seven :
    ((1:ℚ)*(-1))/((1:ℚ)*(-1))=1 ∧
    8*((9:ℚ)^2+3*9*(-5)+3*(-5)^2)/((9+(-5))*(9+3*(-5)))= -7 ∧
    (-7:ℚ)^2=9*(1:ℚ)^6-24*(1:ℚ)^3+64 := by norm_num

/-- The same positive-interval quotient point is obtained from the positive
AP `(1,2,3,4)`, but that AP does not lift to the mixed profile even at its
first term: `1/9` is not a rational cube. -/
theorem positive_quotient_point_does_not_lift :
    0<(1:ℚ) ∧ 0<(1:ℚ) ∧
    3*(1:ℚ)^3*((1+1)*(1+3*1))=8*(1:ℚ)*(1+2*1) ∧
    8*((1:ℚ)^2+3*1*1+3*1^2)/((1+1)*(1+3*1))=7 ∧
    (∀ a : ℚ, (1:ℚ) ≠ 9*a^3) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  intro a ha
  have hh : (3*a)^3=3 := by nlinarith only [ha]
  exact (Erdos672FourCubicSUnitBarrier.no_cube_three (3*a)) hh

/-- The alternating sextic has an elliptic quotient over the cubic extension
with `3α³=8`; this is an algebraic identity, not a point classification. -/
theorem alternating_to_elliptic {K : Type*} [Field K] [CharZero K]
    (α u v : K) (ha : 3*α^3=8) (hden : u-α ≠ 0)
    (hc : v^2=9*u^6-24*u^3+64) :
    let x := α*u/(u-α)^2
    let y := v/(3*(u-α)^3)
    y^2=x^3+9*x^2+6*x+1 := by
  dsimp
  field_simp
  linear_combination hc + (-3*α^3+3*u^3-8)*ha

#print axioms mixed_to_alternating_quotient
#print axioms signed_point_already_in_positive_interval
#print axioms signed_profile_maps_to_one_minus_seven
#print axioms positive_quotient_point_does_not_lift
#print axioms alternating_to_elliptic
end Erdos672FourCubicAlternatingQuotient
