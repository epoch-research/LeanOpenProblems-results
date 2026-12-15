import Mathlib

/-!
# A genus-two quotient of the four-term mixed cubic profile

This file proves an explicit necessary condition, not a nonexistence theorem.
The signed point and the quotient curve are retained to make the remaining
positivity-sensitive obstruction precise.
-/

namespace Erdos672FourCubicQuotient

/-- A signed rational point on the mixed profile, with a negative step and
negative last two terms. -/
theorem signed_point :
    (9:ℚ)=9*(1:ℚ)^3 ∧ 9+(-5:ℚ)=4*(1:ℚ)^3 ∧
    9+2*(-5:ℚ)=(-1:ℚ)^3 ∧ 9+3*(-5:ℚ)=6*(-1:ℚ)^3 := by
  norm_num

/-- Every positive mixed-profile progression maps explicitly to a rational
point on `v²=36u⁶+84u³+1`, in the interval `0<6u³<1` and with `v>0`.
The equations impose all four coefficients, not merely the product. -/
theorem mixed_profile_maps_to_genus_two (n d a b c e : ℚ)
    (hn : 0 < n) (hd : 0 < d)
    (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h2 : n+2*d=c^3) (h3 : n+3*d=6*e^3) :
    ∃ u v : ℚ, 0 < u ∧ 6*u^3 < 1 ∧ 0 < v ∧
      v^2=36*u^6+84*u^3+1 := by
  have ha : 0 < a := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h0])
  have hb : 0 < b := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h1])
  have hc : 0 < c := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h2])
  have he : 0 < e := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h3])
  let u : ℚ := a*b/(c*e)
  let P : ℚ := (n+2*d)*(n+3*d)
  let v : ℚ := 2*(2*n^2+6*n*d+3*d^2)/P
  have hP : 0 < P := by dsimp [P]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hid : 6*u^3*P=n*(n+d) := by
    calc
      6*u^3*P = 6*u^3*(c^3)*(6*e^3) := by dsimp [P]; rw [h2,h3]; ring
      _ = (9*a^3)*(4*b^3) := by
        dsimp [u]
        field_simp
        ring
      _ = n*(n+d) := by rw [h1,h0]
  have hdiff : 0 < P-n*(n+d) := by
    dsimp [P]
    nlinarith [mul_pos hn hd, sq_pos_of_pos hd]
  have hbounded : 6*u^3 < 1 := by
    have hpos : 0 < (1-6*u^3)*P := by nlinarith only [hid,hdiff]
    have := (mul_pos_iff_of_pos_right hP).mp hpos
    linarith
  have hv : 0 < v := by dsimp [v]; positivity
  have heq : v^2=36*u^6+84*u^3+1 := by
    dsimp [v]
    field_simp
    have hh := hid
    dsimp [P] at hh ⊢
    linear_combination
      -(6*u^3*((n+2*d)*(n+3*d))+84*d^2+71*n*d+15*n^2)*hh
  exact ⟨u,v,hu,hbounded,hv,heq⟩

/-- A second genus-two quotient works for either direction of a positive
mixed-profile progression. It only assumes positive endpoints and a nonzero
step; the two middle terms are then automatically positive. -/
theorem mixed_profile_maps_to_symmetric_genus_two_explicit (n d a b c e : ℚ)
    (hn : 0 < n) (hlast : 0 < n+3*d) (hd : d ≠ 0)
    (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h2 : n+2*d=c^3) (h3 : n+3*d=6*e^3) :
    ∃ v : ℚ, 0 < a*e/(b*c) ∧ 27*(a*e/(b*c))^3 < 2 ∧
      v^2=81*(a*e/(b*c))^6-60*(a*e/(b*c))^3+4 := by
  have hmid1 : 0 < n+d := by linarith
  have hmid2 : 0 < n+2*d := by linarith
  have ha : 0 < a := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h0])
  have hb : 0 < b := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h1])
  have hc : 0 < c := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h2])
  have he : 0 < e := (show Odd 3 by decide).pow_pos_iff.mp (by nlinarith [h3])
  let u : ℚ := a*e/(b*c)
  let P : ℚ := (n+d)*(n+2*d)
  let v : ℚ := 4*d*(2*n+3*d)/(3*P)
  have hP : 0 < P := by dsimp [P]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hid : 27*u^3*P=2*n*(n+3*d) := by
    calc
      27*u^3*P = 27*u^3*(4*b^3)*(c^3) := by dsimp [P]; rw [h1,h2]; ring
      _ = 2*(9*a^3)*(6*e^3) := by
        dsimp [u]
        field_simp
        ring
      _ = 2*n*(n+3*d) := by rw [h3,h0]
  have hdiff : 0 < 2*P-2*n*(n+3*d) := by
    dsimp [P]
    nlinarith [sq_pos_of_ne_zero hd]
  have hbound : 27*u^3 < 2 := by
    have hpos : 0 < (2-27*u^3)*P := by nlinarith only [hid,hdiff]
    have := (mul_pos_iff_of_pos_right hP).mp hpos
    linarith
  have heq : v^2=81*u^6-60*u^3+4 := by
    dsimp [v]
    field_simp
    have hh := hid
    dsimp [P] at hh ⊢
    linear_combination (40*d^2+54*d*n+18*n^2-27*u^3*((n+d)*(n+2*d)))*hh
  exact ⟨v,hu,hbound,heq⟩

/-- The existential version of the symmetric quotient theorem. -/
theorem mixed_profile_maps_to_symmetric_genus_two (n d a b c e : ℚ)
    (hn : 0 < n) (hlast : 0 < n+3*d) (hd : d ≠ 0)
    (h0 : n=9*a^3) (h1 : n+d=4*b^3)
    (h2 : n+2*d=c^3) (h3 : n+3*d=6*e^3) :
    ∃ u v : ℚ, 0 < u ∧ 27*u^3 < 2 ∧
      v^2=81*u^6-60*u^3+4 := by
  obtain ⟨v,hu,hbound,heq⟩ :=
    mixed_profile_maps_to_symmetric_genus_two_explicit n d a b c e
      hn hlast hd h0 h1 h2 h3
  exact ⟨a*e/(b*c),v,hu,hbound,heq⟩

/-- The signed point gives `u=1`, outside the symmetric positive interval. -/
theorem signed_point_symmetric_quotient : (1:ℚ) > 0 ∧
    ¬ (27*(1:ℚ)^3 < 2) ∧
    (5:ℚ)^2 = 81*(1:ℚ)^6-60*(1:ℚ)^3+4 := by
  norm_num

/-- At the signed point the quotient has `u=1`, outside the positive
interval, and either choice of sign of `v=11`. -/
theorem signed_point_quotient : (1:ℚ) > 0 ∧ ¬ (6*(1:ℚ)^3 < 1) ∧
    (11:ℚ)^2 = 36*(1:ℚ)^6+84*(1:ℚ)^3+1 := by
  norm_num

#print axioms signed_point
#print axioms mixed_profile_maps_to_genus_two
#print axioms signed_point_quotient
#print axioms mixed_profile_maps_to_symmetric_genus_two
#print axioms mixed_profile_maps_to_symmetric_genus_two_explicit
#print axioms signed_point_symmetric_quotient

end Erdos672FourCubicQuotient
