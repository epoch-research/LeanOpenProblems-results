import Submission.Erdos672FourCubicPartial

/-! A cube-step exclusion without coprimality. -/

namespace Erdos672FourCubicCubeStep
open Erdos672CubicDescent Erdos672FourCubicPartial

/-- Exact rational points on the auxiliary Mordell curve `y²=x³+1`. -/
theorem cubic_plus_one_rational_points (x y : ℚ) (hy : y^2=x^3+1) :
    (x= -1 ∧ y=0) ∨ (x=0 ∧ (y=1 ∨ y= -1)) ∨
      (x=2 ∧ (y=3 ∨ y= -3)) := by
  by_cases hx : x=0
  · right; left
    refine ⟨hx,?_⟩
    rw [hx] at hy
    have hfac : (y-1)*(y+1)=0 := by nlinarith only [hy]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  · have hx2 : x^2 ≠ 0 := pow_ne_zero _ hx
    have hmap : (y*(x^3-8)/x^3)^2=((x^3+4)/x^2)^3-27 := by
      field_simp
      linear_combination (x^3-8)^2*hy
    have hX := (mordell_minus_twentyseven_rational_point
      ((x^3+4)/x^2) (y*(x^3-8)/x^3) hmap).1
    have heq : x^3+4=3*x^2 := (div_eq_iff hx2).mp hX
    have hfac : (x-2)^2*(x+1)=0 := by
      calc
        _ = x^3-3*x^2+4 := by ring
        _ = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · have hx2' : x=2 := by nlinarith [sq_nonneg (x-2)]
      right; right
      refine ⟨hx2',?_⟩
      rw [hx2'] at hy
      have hyfac : (y-3)*(y+3)=0 := by nlinarith only [hy]
      rcases mul_eq_zero.mp hyfac with h | h
      · left; linarith
      · right; linarith
    · have hx1 : x= -1 := by linarith
      left
      refine ⟨hx1,?_⟩
      rw [hx1] at hy
      nlinarith [sq_nonneg y]

/-- For a nonzero rational step whose square is a rational cube, a cube
product forces a zero term.  This signed statement has no order or
coprimality hypotheses. -/
theorem four_rational_cube_product_eq_zero_if_step_square_cube (n d q u : ℚ)
    (hd : d ≠ 0) (hstep : d^2=u^3)
    (hp : n*(n+d)*(n+2*d)*(n+3*d)=q^3) : q=0 := by
  have hu : u ≠ 0 := by
    intro hu
    rw [hu] at hstep
    have hd2 : d^2=0 := by simpa using hstep
    exact (pow_ne_zero 2 hd) hd2
  let X : ℚ := n*(n+3*d)
  have hprod : X*(X+2*d^2)=q^3 := by
    calc
      X*(X+2*d^2)=n*(n+d)*(n+2*d)*(n+3*d) := by dsimp [X]; ring
      _=q^3 := hp
  let x : ℚ := q*u/d^2
  let y : ℚ := (X+d^2)/d^2
  have hy : y^2=x^3+1 := by
    dsimp [x,y]
    field_simp
    linear_combination d^2*hprod+q^3*hstep
  rcases cubic_plus_one_rational_points x y hy with h | h | h
  · have heq : X+d^2=0 := by
      have hh := (div_eq_iff (pow_ne_zero 2 hd)).mp h.2
      linarith
    have hX : n*(n+3*d)= -d^2 := by dsimp [X] at heq; linarith
    have h5 : ((2*n+3*d)/d)^2=(5:ℚ) := by
      field_simp
      nlinarith only [hX]
    have hbad : ¬ IsSquare (5:ℚ) := by norm_num
    exact False.elim (hbad ⟨(2*n+3*d)/d, by simpa only [pow_two] using h5.symm⟩)
  · have hx0 : q*u=0 := by
      have hh := (div_eq_iff (pow_ne_zero 2 hd)).mp h.1
      linarith
    exact (mul_eq_zero.mp hx0).resolve_right hu
  · obtain ⟨hx2,hy3 | hym3⟩ := h
    · have heq : X+d^2=3*d^2 := (div_eq_iff (pow_ne_zero 2 hd)).mp hy3
      have hX : n*(n+3*d)=2*d^2 := by dsimp [X] at heq; linarith
      have h17 : ((2*n+3*d)/d)^2=(17:ℚ) := by
        field_simp
        nlinarith only [hX]
      have hbad : ¬ IsSquare (17:ℚ) := by norm_num
      exact False.elim (hbad ⟨(2*n+3*d)/d, by simpa only [pow_two] using h17.symm⟩)
    · have heq : X+d^2= -3*d^2 := (div_eq_iff (pow_ne_zero 2 hd)).mp hym3
      have hX : n*(n+3*d)= -4*d^2 := by dsimp [X] at heq; linarith
      have hbad : (2*n+3*d)^2= -7*d^2 := by nlinarith only [hX]
      nlinarith [sq_nonneg (2*n+3*d), sq_pos_of_ne_zero hd]

/-- An equivalent form says that one of the four signed rational AP terms is
zero; the converse is immediate because their product is zero. -/
theorem four_rational_cube_product_iff_zero_term_if_step_square_cube
    (n d q u : ℚ) (hd : d ≠ 0) (hstep : d^2=u^3) :
    n*(n+d)*(n+2*d)*(n+3*d)=q^3 ↔
      q=0 ∧ (n=0 ∨ n+d=0 ∨ n+2*d=0 ∨ n+3*d=0) := by
  constructor
  · intro hp
    have hq := four_rational_cube_product_eq_zero_if_step_square_cube n d q u hd hstep hp
    refine ⟨hq,?_⟩
    rw [hq] at hp
    rcases mul_eq_zero.mp hp with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro ⟨rfl,h | h | h | h⟩ <;> simp [h]

/-- If a positive rational four-term AP has a cube product then the square
of its step cannot itself be a rational cube.  No gcd assumption is used. -/
theorem four_rational_product_not_cube_if_step_square_cube (n d q u : ℚ)
    (hn : 0<n) (hd : 0<d) (hstep : d^2=u^3) :
    n*(n+d)*(n+2*d)*(n+3*d) ≠ q^3 := by
  intro hp
  have hu3 : 0<u^3 := by rw [← hstep]; positivity
  have hu : 0<u := (show Odd 3 by decide).pow_pos_iff.mp hu3
  have hq3 : 0<q^3 := by rw [←hp]; positivity
  have hq : 0<q := (show Odd 3 by decide).pow_pos_iff.mp hq3
  have hdne : d ≠ 0 := ne_of_gt hd
  let X : ℚ := n*(n+3*d)
  have hprod : X*(X+2*d^2)=q^3 := by
    calc
      X*(X+2*d^2)=n*(n+d)*(n+2*d)*(n+3*d) := by dsimp [X]; ring
      _=q^3 := hp
  let x : ℚ := q*u/d^2
  let y : ℚ := (X+d^2)/d^2
  have hx : 0<x := by dsimp [x]; positivity
  have hypos : 0<y := by dsimp [y,X]; positivity
  have hy : y^2=x^3+1 := by
    dsimp [x,y]
    field_simp
    linear_combination d^2*hprod+q^3*hstep
  rcases cubic_plus_one_rational_points x y hy with h | h | h
  · linarith [h.1]
  · linarith [h.1]
  · obtain ⟨hx2,hy3 | hym3⟩ := h
    · have heq : X+d^2=3*d^2 := (div_eq_iff (pow_ne_zero 2 hdne)).mp hy3
      have hX : n*(n+3*d)=2*d^2 := by dsimp [X] at heq; linarith
      have h17 : ((2*n+3*d)/d)^2=(17:ℚ) := by
        field_simp
        nlinarith only [hX]
      have hbad : ¬ IsSquare (17:ℚ) := by norm_num
      apply hbad
      exact ⟨(2*n+3*d)/d, by simpa only [pow_two] using h17.symm⟩
    · linarith

/-- In particular a rational-cube step is impossible. -/
theorem four_rational_product_not_cube_of_cube_step (n t q : ℚ)
    (hn : 0<n) (ht : 0<t) :
    n*(n+t^3)*(n+2*t^3)*(n+3*t^3) ≠ q^3 := by
  have hd : 0<t^3 := by positivity
  have hs : (t^3)^2=(t^2)^3 := by ring
  exact four_rational_product_not_cube_if_step_square_cube n (t^3) q (t^2) hn hd hs

/-- Every exponent divisible by 3 is excluded at cube steps, without gcd. -/
theorem product4_not_multiple_three_of_cube_step {n d q l t : ℕ}
    (hn : 0<n) (hd : 0<d) (hl : 3 ∣ l) (hstep : d=t^3) :
    product4 n d ≠ q^l := by
  obtain ⟨r,rfl⟩ := hl
  intro hp
  have hq : product4 n d=(q^r)^3 := by simpa only [Nat.mul_comm 3 r, pow_mul] using hp
  have hpq : (n:ℚ)*((n:ℚ)+d)*((n:ℚ)+2*d)*((n:ℚ)+3*d)=((q^r:ℕ):ℚ)^3 := by
    exact_mod_cast hq
  have hnq : 0<(n:ℚ) := by exact_mod_cast hn
  have hdq : 0<(d:ℚ) := by exact_mod_cast hd
  have hs : (d:ℚ)^2=((t:ℚ)^2)^3 := by
    have hh : (d:ℚ)=(t:ℚ)^3 := by exact_mod_cast hstep
    rw [hh]
    ring
  exact (four_rational_product_not_cube_if_step_square_cube n d ((q^r:ℕ):ℚ) ((t:ℚ)^2) hnq hdq hs) hpq

#print axioms four_rational_cube_product_eq_zero_if_step_square_cube
#print axioms four_rational_cube_product_iff_zero_term_if_step_square_cube
#print axioms cubic_plus_one_rational_points
#print axioms four_rational_product_not_cube_if_step_square_cube
#print axioms four_rational_product_not_cube_of_cube_step
#print axioms product4_not_multiple_three_of_cube_step
end Erdos672FourCubicCubeStep
