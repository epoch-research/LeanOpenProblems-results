import Submission.Erdos672FourCubicCubeStep

/-!
# Double-cube steps via the Fermat cubic

An explicit 3-isogeny and Fermat's theorem classify `y²=x³+16`.
This gives a signed, gcd-free exclusion for steps twice a rational cube.
It does not establish the unrestricted length-four statement.
-/

namespace Erdos672FourCubicDoubleCubeStep
open Erdos672FourCubicPartial

/-- The rational points on the Fermat-cubic Mordell curve. -/
theorem mordell_minus_432_points (X Y : ℚ) (h : Y^2=X^3-432) :
    X=12 ∧ (Y=36 ∨ Y= -36) := by
  have hX : X ≠ 0 := by
    intro h0
    rw [h0] at h
    nlinarith [sq_nonneg Y]
  let a : ℚ := (36+Y)/(6*X)
  let b : ℚ := (36-Y)/(6*X)
  have hab : a^3+b^3=1^3 := by
    dsimp [a,b]
    field_simp
    linear_combination 216*h
  have hF := fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree
  have habzero : a=0 ∨ b=0 := by
    by_contra hz
    push Not at hz
    exact hF a b 1 hz.1 hz.2 (by norm_num) hab
  have hY : Y=36 ∨ Y= -36 := by
    rcases habzero with ha | hb
    · right
      dsimp [a] at ha
      have hh := (div_eq_zero_iff).mp ha
      rcases hh with hh | hh
      · linarith
      · exact False.elim (by exact (mul_ne_zero (by norm_num) hX) hh)
    · left
      dsimp [b] at hb
      have hh := (div_eq_zero_iff).mp hb
      rcases hh with hh | hh
      · linarith
      · exact False.elim (by exact (mul_ne_zero (by norm_num) hX) hh)
  have hX3 : X^3=(12:ℚ)^3 := by rcases hY with hY | hY <;> rw [hY] at h <;> norm_num at h ⊢ <;> linarith
  have hcube : Function.Injective (fun x : ℚ => x^3) := (show Odd 3 by decide).strictMono_pow.injective
  exact ⟨hcube hX3,hY⟩

private lemma no_root_mod_five (x : ZMod 5) : x^3-12*x^2+64 ≠ 0 := by
  revert x
  decide

private lemma no_rat_root (x : ℚ) : x^3-12*x^2+64 ≠ 0 := by
  intro hx
  let P : Polynomial ℤ := Polynomial.X^3 - Polynomial.C 12 * Polynomial.X^2 + Polynomial.C 64
  have hmonic : P.Monic := by dsimp [P]; monicity <;> norm_num
  have hroot : Polynomial.aeval x P = 0 := by
    dsimp [P]
    simp only [map_add,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    exact hx
  obtain ⟨r,hr,hrdiv⟩ := exists_integer_of_is_root_of_monic hmonic hroot
  have hrq : x=(r:ℚ) := by simpa using hr
  rw [hrq] at hx
  have hrz : r^3-12*r^2+64=0 := by exact_mod_cast hx
  have hr5 : (r:ZMod 5)^3-12*(r:ZMod 5)^2+64=0 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod 5)) hrz
  exact (no_root_mod_five r) hr5

/-- The other isogeny partner of the Fermat cubic has only the points `(0,±4)`. -/
theorem cubic_plus_sixteen_rational_points (x y : ℚ) (h : y^2=x^3+16) :
    x=0 ∧ (y=4 ∨ y= -4) := by
  have hx : x=0 := by
    by_contra hx
    have hX : ((x^3+64)/x^2)^3-432=(y*(x^3-128)/x^3)^2 := by
      field_simp
      linear_combination -(x^3-128)^2*h
    have h12 := (mordell_minus_432_points ((x^3+64)/x^2)
      (y*(x^3-128)/x^3) hX.symm).1
    have hx3 : x^3+64=12*x^2 := (div_eq_iff (pow_ne_zero 2 hx)).mp h12
    exact no_rat_root x (by linarith)
  rw [hx] at h
  have hfac : (y-4)*(y+4)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨hx,Or.inl (by linarith)⟩
  · exact ⟨hx,Or.inr (by linarith)⟩

/-- A double-cube rational step only permits cube products equal to zero,
without positivity or coprimality restrictions. -/
theorem signed_product_zero_of_double_cube_step (n t q : ℚ) (ht : t ≠ 0)
    (hp : n*(n+2*t^3)*(n+4*t^3)*(n+6*t^3)=q^3) : q=0 := by
  let d : ℚ := 2*t^3
  let X : ℚ := n*(n+3*d)
  have hprod : X*(X+2*d^2)=q^3 := by
    calc
      X*(X+2*d^2)=n*(n+d)*(n+2*d)*(n+3*d) := by dsimp [X]; ring
      _=q^3 := by dsimp [d]; nlinarith only [hp]
  let x : ℚ := q/t^4
  let y : ℚ := (X+d^2)/t^6
  have hy : y^2=x^3+16 := by
    dsimp [x,y]
    field_simp
    dsimp [d] at hprod ⊢
    linear_combination hprod
  have hx := (cubic_plus_sixteen_rational_points x y hy).1
  dsimp [x] at hx
  exact (div_eq_zero_iff).mp hx |>.resolve_right (pow_ne_zero 4 ht)

/-- Double-cube steps are excluded for all exponents divisible by three,
without gcd assumptions. -/
theorem product4_not_multiple_three_of_double_cube_step {n d q l t : ℕ}
    (hn : 0<n) (hd : 0<d) (hl : 3 ∣ l) (hstep : d=2*t^3) :
    product4 n d ≠ q^l := by
  obtain ⟨r,rfl⟩ := hl
  intro hp
  have hq : product4 n d=(q^r)^3 := by simpa only [Nat.mul_comm 3 r, pow_mul] using hp
  have hpq : (n:ℚ)*((n:ℚ)+2*(t:ℚ)^3)*((n:ℚ)+4*(t:ℚ)^3)*
      ((n:ℚ)+6*(t:ℚ)^3)=((q^r:ℕ):ℚ)^3 := by
    have hpq' : (n:ℚ)*((n:ℚ)+d)*((n:ℚ)+2*d)*((n:ℚ)+3*d)=((q^r:ℕ):ℚ)^3 := by exact_mod_cast hq
    have hstepq : (d:ℚ)=2*(t:ℚ)^3 := by exact_mod_cast hstep
    rw [hstepq] at hpq'
    nlinarith only [hpq']
  have ht : (t:ℚ) ≠ 0 := by
    have htt : t ≠ 0 := by intro ht0; subst t; simp at hstep; omega
    exact_mod_cast htt
  have hqzero := signed_product_zero_of_double_cube_step n t ((q^r:ℕ):ℚ) ht hpq
  have hnq : 0<(n:ℚ) := by exact_mod_cast hn
  have htpos : 0<(t:ℚ) := by
    have ht' : 0<t := Nat.pos_of_ne_zero (by exact_mod_cast ht)
    exact_mod_cast ht'
  have hprodpos : 0<(n:ℚ)*((n:ℚ)+2*(t:ℚ)^3)*((n:ℚ)+4*(t:ℚ)^3)*
      ((n:ℚ)+6*(t:ℚ)^3) := by positivity
  rw [hqzero] at hpq
  exact (ne_of_gt hprodpos) hpq

#print axioms mordell_minus_432_points
#print axioms cubic_plus_sixteen_rational_points
#print axioms signed_product_zero_of_double_cube_step
#print axioms product4_not_multiple_three_of_double_cube_step
end Erdos672FourCubicDoubleCubeStep
