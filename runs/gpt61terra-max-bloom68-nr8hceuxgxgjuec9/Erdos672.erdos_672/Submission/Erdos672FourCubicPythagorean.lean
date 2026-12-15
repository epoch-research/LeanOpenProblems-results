import Submission.Erdos672FourCubicReduction

/-!
# A Pythagorean parametrisation of the bounded genus-two component

The equivalence below is unconditional.  It does not prove that the rational
cube condition on the right is impossible; in the mixed-profile case the
remaining positive cubic system is still the original global obstruction.
-/

namespace Erdos672FourCubicPythagorean

/-- The bounded real component of the genus-two sextic has an explicit
rational Pythagorean parametrisation. -/
theorem positive_oval_iff_pythagorean (u : ℚ) (hu : 0 < u) :
    (27*u^3 < 2 ∧ ∃ v : ℚ, v^2=81*u^6-60*u^3+4) ↔
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧ 3*u^3*(2*r+1)*(r+2)=2*r := by
  constructor
  · rintro ⟨hbound,v,hv⟩
    let t : ℚ := u^3
    have ht : 0 < t := by dsimp [t]; positivity
    have htbd : 27*t < 2 := by simpa [t] using hbound
    have hv' : v^2=81*t^2-60*t+4 := by dsimp [t]; nlinarith only [hv]
    let w : ℚ := |v|
    have hw : 0 ≤ w := abs_nonneg _
    have hw2 : w^2=81*t^2-60*t+4 := by dsimp [w]; simpa only [sq_abs] using hv'
    have hgap : 0 < 2-27*t := by linarith
    have hgap2 : 0 < 2-3*t := by linarith
    have hvpos : 0 < w := by
      have hp := mul_pos hgap hgap2
      nlinarith [hw2]
    let h : ℚ := 2-15*t
    have hh : 12*t < h := by dsimp [h]; linarith
    have hhpos : 0 < h := by linarith
    have hden : 0 < h+w := by linarith
    let r : ℚ := 12*t/(h+w)
    have hr : 0 < r := by dsimp [r]; positivity
    have hrlt : r < 1 := by
      dsimp [r]
      apply (div_lt_one hden).2
      linarith
    refine ⟨r,hr,hrlt,?_⟩
    change 3*t*(2*r+1)*(r+2)=2*r
    dsimp [r]
    field_simp
    dsimp [h]

    linear_combination 6*hw2
  · rintro ⟨r,hr,hrlt,heq⟩
    let t : ℚ := u^3
    let D : ℚ := (2*r+1)*(r+2)
    have hD : 0 < D := by dsimp [D]; positivity
    have hdeq : 3*t*D=2*r := by
      dsimp [t,D]
      nlinarith only [heq]
    have hlt : 27*t < 2 := by
      have hs : 0 < (r-1)^2 := sq_pos_of_ne_zero (by linarith)
      have hh : (2-27*t)*D = 4*(r-1)^2 := by
        dsimp [D] at hdeq ⊢
        linear_combination -9*hdeq
      have hp : 0 < (2-27*t)*D := by nlinarith [hh]
      have := (mul_pos_iff_of_pos_right hD).mp hp
      linarith
    refine ⟨by simpa [t] using hlt, ?_⟩
    let v : ℚ := 4*(1-r^2)/D
    refine ⟨v, ?_⟩
    suffices hvv : v^2=81*t^2-60*t+4 by
      dsimp [t] at hvv
      nlinarith only [hvv]
    dsimp [v]
    field_simp
    dsimp [D] at hdeq ⊢
    linear_combination (-54*r^2*t+40*r^2-135*r*t+82*r-54*t+40)*hdeq

/-- In the original mixed profile, the positive Pythagorean factors are
`r=3a³` and `s=2e³`, with `2r+s=4b³` and `r+2s=c³`.
This identifies the branch that survives the elementary cube-product test. -/
theorem mixed_roots_give_pythagorean_parameter (a b c e : ℚ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h1 : 3*a^3+e^3=2*b^3) (h2 : 3*a^3+4*e^3=c^3)
    (hlt : 3*a^3 < 2*e^3) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧
      3*(a*e/(b*c))^3*(2*r+1)*(r+2)=2*r := by
  let r : ℚ := 3*a^3/(2*e^3)
  have he0 : e ≠ 0 := ne_of_gt he
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hc0 : c ≠ 0 := ne_of_gt hc
  have hr : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by
    dsimp [r]
    apply (div_lt_one (by positivity)).2
    exact hlt
  have h2r : 2*r+1=2*b^3/e^3 := by
    dsimp [r]
    field_simp
    linear_combination h1
  have hr2 : r+2=c^3/(2*e^3) := by
    dsimp [r]
    field_simp
    linear_combination h2
  refine ⟨r,hr,hrlt,?_⟩
  rw [h2r,hr2]
  dsimp [r]
  field_simp

/-- One valuation branch in the Pythagorean descent is excluded by the
already-proved three-term positive cube-product theorem. -/
theorem pythagorean_profile_1_2_12_3_impossible (a b c e : ℚ)
    (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h1 : 2*a^3+2*b^3=12*c^3)
    (h2 : a^3+4*b^3=3*e^3) (hlt : a^3 < 2*b^3) : False := by
  let A : ℚ := 6*b^3
  let B : ℚ := 3*e^3
  let C : ℚ := 12*c^3
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; nlinarith only [h1,h2]
  have hne : A ≠ B := by dsimp [A,B]; nlinarith only [h2,hlt]
  have hp : A*B*C=(6*b*e*c)^3 := by dsimp [A,B,C]; ring
  exact (Erdos672CubicDescent.positive_rational_AP_product_not_cube
    A B C (6*b*e*c) hA hB hC hap hne) hp

/-- The reflected valuation branch is excluded by the same theorem. -/
theorem pythagorean_profile_2_1_3_12_impossible (a b c e : ℚ)
    (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h1 : 4*a^3+b^3=3*c^3)
    (h2 : 2*a^3+2*b^3=12*e^3) (hlt : 2*a^3 < b^3) : False := by
  let A : ℚ := 6*a^3
  let B : ℚ := 3*c^3
  let C : ℚ := 12*e^3
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hap : A+C=2*B := by dsimp [A,B,C]; nlinarith only [h1,h2]
  have hne : A ≠ B := by dsimp [A,B]; nlinarith only [h1,hlt]
  have hp : A*B*C=(6*a*c*e)^3 := by dsimp [A,B,C]; ring
  exact (Erdos672CubicDescent.positive_rational_AP_product_not_cube
    A B C (6*a*c*e) hA hB hC hap hne) hp

#print axioms positive_oval_iff_pythagorean
#print axioms mixed_roots_give_pythagorean_parameter
#print axioms pythagorean_profile_1_2_12_3_impossible
#print axioms pythagorean_profile_2_1_3_12_impossible
end Erdos672FourCubicPythagorean
