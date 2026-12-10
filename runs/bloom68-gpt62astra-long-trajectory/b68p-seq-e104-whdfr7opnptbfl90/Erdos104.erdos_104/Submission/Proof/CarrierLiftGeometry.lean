import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic

/-! # The signed-square lift of a unit corner

The lift identities are polynomial identities; positive definiteness is used only to
exclude a real ruling. The point coordinates are ordinary Cartesian coordinates,
including after extension to a non-ordered field. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix Polynomial
abbrev P2 (K : Type*) := Fin 2 → K
abbrev P3 (K : Type*) := Fin 3 → K
variable {K : Type*}
section Ring
variable [CommRing K]

def dot (p q : P2 K) := p 0*q 0+p 1*q 1
def bracket (p q : P2 K) := p 0*q 1-p 1*q 0
def Q (p : P2 K) := dot p p
def squareXY (p : P2 K) : P2 K := ![p 0^2-p 1^2,2*p 0*p 1]
def lift (p : P2 K) : P3 K := ![squareXY p 0,squareXY p 1,Q p^2-2*Q p]
def surface {R : Type*} [CommRing R] (x y z : R) : R := (x^2+y^2-z)^2-4*(x^2+y^2)

@[simp] theorem surface_lift (p : P2 K) : surface (lift p 0) (lift p 1) (lift p 2) = 0 := by
  simp [surface,lift,squareXY,Q,dot]; ring

theorem bracket_square (p q : P2 K) : bracket (squareXY p) (squareXY q) = 2*bracket p q*dot p q := by
  simp [bracket,squareXY,dot]; ring

end Ring
section Field
variable [Field K] [CharZero K] {a b c h : P2 K}
/-- The three cyclic polarizations, with no division by an area determinant. -/
theorem polarizations (ha : Q (a-h) = 1) (hb : Q (b-h) = 1) (hc : Q (c-h) = 1)
    (hs : Q (a+b+c-h) = 1) : let d := (2 : ℕ) • h-a-b-c
    dot d a = dot b c ∧ dot d b = dot c a ∧ dot d c = dot a b := by
  dsimp only; simp only [Q,dot, Pi.sub_apply,Pi.add_apply,two_nsmul] at *
  refine ⟨?_,?_,?_⟩
  · linear_combination (hb+hc-ha-hs)/2
  · linear_combination (ha+hc-hb-hs)/2
  · linear_combination (ha+hb-hc-hs)/2

theorem squares_collinear (ha : Q (a-h) = 1) (hb : Q (b-h) = 1) (hc : Q (c-h) = 1)
    (hs : Q (a+b+c-h) = 1) : bracket (squareXY b-squareXY a) (squareXY c-squareXY a) = 0 := by
  obtain ⟨p,q,r⟩ := polarizations ha hb hc hs
  have hh (d : P2 K) : bracket b c*dot d a + bracket c a*dot d b + bracket a b*dot d c = 0 := by
    simp only [bracket,dot]; ring
  have hz := hh ((2:ℕ) • h-a-b-c)
  rw [p,q,r] at hz
  calc _ = bracket (squareXY b) (squareXY c) + bracket (squareXY c) (squareXY a) +
             bracket (squareXY a) (squareXY b) := by simp only [bracket, Pi.sub_apply]; ring
       _ = 0 := by simp only [bracket_square]; linear_combination 2*hz

omit [CharZero K] in
/-- The height on a fixed circle is affine in the signed square, including its intercept. -/
theorem circle_plane {p h : P2 K} (hp : Q (p-h) = 1) :
    lift p 2 = 2*dot (squareXY p) (squareXY h) - (Q h-1)^2 := by
  simp [lift,Q,dot,squareXY] at *
  linear_combination (p 0^2+p 1^2+2*p 0*h 0+2*p 1*h 1+h 0^2+h 1^2-1)*hp

theorem lifts_collinear (ha : Q (a-h) = 1) (hb : Q (b-h) = 1) (hc : Q (c-h) = 1)
    (hs : Q (a+b+c-h) = 1) (hab : squareXY b ≠ squareXY a) :
    ∃ l : K, lift c = lift a + l • (lift b-lift a) := by
  have he := squares_collinear ha hb hc hs
  simp only [bracket,Pi.sub_apply] at he
  let u := squareXY a; let v := squareXY b; let w := squareXY c
  change (v 0-u 0)*(w 1-u 1)-(v 1-u 1)*(w 0-u 0)=0 at he
  have hex : ∃ l : K, ∀ i, w i = u i + l*(v i-u i) := by
    by_cases h0 : v 0 = u 0
    · have h1 : v 1-u 1 ≠ 0 := sub_ne_zero.mpr (fun e ↦ hab (funext fun i ↦ by fin_cases i <;> assumption))
      refine ⟨(w 1-u 1)/(v 1-u 1),?_⟩
      intro i
      rw [h0,sub_self,zero_mul,zero_sub,neg_eq_zero] at he
      fin_cases i <;> simp [h0,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left h1),h1]
    · have hn := sub_ne_zero.mpr h0
      refine ⟨(w 0-u 0)/(v 0-u 0),fun i ↦ ?_⟩
      fin_cases i
      · simp [hn]
      · change w 1 = u 1 + (w 0-u 0)/(v 0-u 0)*(v 1-u 1)
        field_simp; linear_combination he
  obtain ⟨l,hl⟩ := hex
  refine ⟨l,funext fun i ↦ ?_⟩
  fin_cases i
  · exact hl 0
  · exact hl 1
  · change lift c 2 = lift a 2 + l*(lift b 2-lift a 2)
    rw [circle_plane hc,circle_plane ha,circle_plane hb]
    simp only [dot]; rw [show squareXY c 0 = _ from hl 0,show squareXY c 1 = _ from hl 1]
    dsimp only [u,v]; ring
end Field
section Lines
variable [Field K]

def lineSection (o v : P3 K) : K[X] := surface (C (o 0)+X*C (v 0))
  (C (o 1)+X*C (v 1)) (C (o 2)+X*C (v 2))

private theorem expand_surface (a b c d e f T : K[X]) : surface (a+T*d) (b+T*e) (c+T*f) =
    (d^2+e^2)^2*T^4 + 2*(d^2+e^2)*(2*a*d+2*b*e-f)*T^3 +
    ((2*a*d+2*b*e-f)^2 + 2*(a^2+b^2-c)*(d^2+e^2)-4*(d^2+e^2))*T^2 +
    (2*(a^2+b^2-c)*(2*a*d+2*b*e-f)-8*(a*d+b*e))*T + surface a b c := by unfold surface; ring

theorem lineSection_coeff_four (o v : P3 K) : (lineSection o v).coeff 4 = (v 0^2+v 1^2)^2 := by
  rw [lineSection,expand_surface]; unfold surface
  simp only [← C_ofNat,← C_pow,← C_add,← C_sub,← C_mul,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

/-- Over *any* characteristic-zero field the only possible line directions
are isotropic, in the zero-height plane. In fact the whole line is there. -/
theorem complex_line_zero [CharZero K] (o : P3 K) {v : P3 K} (hv : v ≠ 0) (h : lineSection o v = 0) :
    v 0^2+v 1^2 = 0 ∧ v 2 = 0 ∧ o 2 = 0 := by
  have e := lineSection_coeff_four o v
  rw [h,coeff_zero] at e
  have iso : v 0^2+v 1^2=0 := by simpa using e.symm
  let A := o 0^2+o 1^2; let B := 2*o 0*v 0+2*o 1*v 1
  let D := B-v 2
  have exp : lineSection o v = C (D^2)*X^2 + C (2*(A-o 2)*D-4*B)*X + C ((A-o 2)^2-4*A) := by
    rw [lineSection,expand_surface]; unfold surface
    simp only [← C_ofNat,← C_pow,← C_add,← C_sub,← C_mul,iso,map_zero,mul_zero,zero_mul,add_zero,sub_zero]
    dsimp only [A,B,D]; simp only [map_sub,map_add,map_mul,map_pow,map_ofNat]; ring
  have coef (j : ℕ) := congrArg (fun p : K[X] ↦ p.coeff j) (exp.symm.trans h)
  have hd := coef 2; have hb := coef 1; have ha := coef 0
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hd hb ha
  norm_num at hd hb ha
  rw [hd] at hb; simp at hb
  have v2 : v 2 = 0 := by dsimp [D] at hd; linear_combination hb-hd
  have v0 : v 0 ≠ 0 := by
    intro h0; have h1 : v 1 = 0 := by simpa [h0] using iso
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hA : A = 0 := (mul_eq_zero.mp (show A*(v 0)^2=0 by
    dsimp [A]; dsimp [B] at hb; linear_combination (o 0*v 0-o 1*v 1)/2*hb+(o 1)^2*iso)).resolve_right (pow_ne_zero _ v0)
  exact ⟨iso,v2,by simpa [hA] using ha⟩

/-- Even a vertical real line is not contained in the surface. -/
theorem lineSection_ne_zero [LinearOrder K] [IsStrictOrderedRing K] (o : P3 K) {v : P3 K} (hv : v ≠ 0) : lineSection o v ≠ 0 := by
  intro e
  have he := lineSection_coeff_four o v
  rw [e,coeff_zero] at he
  have h : v 0^2+v 1^2 = 0 := by simpa using he.symm
  have a : v 0 = 0 := by nlinarith [sq_nonneg (v 1),sq_nonneg (v 0)]
  have b : v 1 = 0 := by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
  have eq : lineSection o v = C (v 2^2)*X^2 + C (-2*(o 0^2+o 1^2-o 2)*v 2)*X + C (surface (o 0) (o 1) (o 2)) := by
    simp [lineSection,surface,a,b,C_ofNat]; ring
  have hc := congrArg (fun p : K[X] ↦ p.coeff 2) (eq.symm.trans e)
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,coeff_zero] at hc
  norm_num at hc
  apply hv; funext i; fin_cases i
  · exact a
  · exact b
  · exact hc
end Lines
end
end Audit104.CarrierLift
