import Mathlib

/-!
# The polynomial of a two-hub word on a line

The first and second variables are the two output abscissas, not the common
input abscissa. Hubs are actual complex points, so we retain the sign of their
height even though the one-step relation uses its square.
-/

noncomputable section
namespace Erdos104.LineWord20

abbrev Plane := MvPolynomial (Fin 2) ℂ

/-- The exact real one-step relation, with no divisions. -/
def Rel (c : ℂ) (a b : ℝ) : Prop :=
  ((a - c.re)^2 + c.im^2) * ((b - c.re)^2 + c.im^2) = 4 * c.im^2

section Ring
variable {R : Type*} [CommRing R]

def quad (u s x : R) := (x-u)^2+s

def num (s A : R) := 4*s-s*A

/-- Denominator-cleared square-difference equation. -/
def elim (r s t A B : R) :=
  (num s A * B - num t B * A + r^2*A*B)^2 - 4*r^2*num s A*A*B^2

def word (u s w t x y : R) := elim (w-u) s t (quad u s x) (quad w t y)

theorem map_word {S : Type*} [CommRing S] (f : R →+* S) (u s w t x y : R) :
    f (word u s w t x y) = word (f u) (f s) (f w) (f t) (f x) (f y) := by
  simp [word, elim, quad, num, map_ofNat]

private lemma word_of_rel {u s w t a x y : R}
    (h : quad u s a * quad u s x = 4*s) (k : quad w t a * quad w t y = 4*t) :
    word u s w t x y = 0 := by
  let A := quad u s x
  let B := quad w t y
  have e : num s A = (a-u)^2*A := by
    change ((a-u)^2+s)*A = 4*s at h
    unfold num; linear_combination -h
  have f : num t B = (a-w)^2*B := by
    change ((a-w)^2+t)*B = 4*t at k
    unfold num; linear_combination -k
  change elim (w-u) s t A B = 0
  rw [elim, e, f]; ring

end Ring

/-- The two-step eliminant in the requested `(x,y)` order. -/
def H (c d : ℂ) : Plane :=
  word (MvPolynomial.C (c.re : ℂ)) (MvPolynomial.C ((c.im : ℂ)^2))
    (MvPolynomial.C (d.re : ℂ)) (MvPolynomial.C ((d.im : ℂ)^2))
    (MvPolynomial.X 0) (MvPolynomial.X 1)

lemma eval_H (c d x y : ℂ) : MvPolynomial.eval ![x,y] (H c d) =
    word (c.re : ℂ) ((c.im : ℂ)^2) (d.re : ℂ) ((d.im : ℂ)^2) x y := by
  simp [H, map_word]

theorem eval_H_of_rel {c d : ℂ} {a b b' : ℝ} (hc : Rel c a b) (hd : Rel d a b') :
    MvPolynomial.eval ![(b : ℂ), (b' : ℂ)] (H c d) = 0 := by
  rw [eval_H]
  apply word_of_rel (a := (a:ℂ)) <;> unfold quad <;> exact_mod_cast ‹Rel _ _ _›

/-- `c` itself is a root of the quadratic denominator for `c`. -/
lemma quad_self (c : ℂ) : quad (c.re : ℂ) ((c.im : ℂ)^2) c = 0 := by
  have h : c - (c.re : ℂ) = (c.im : ℂ) * Complex.I := by linear_combination -(Complex.re_add_im c)
  simp [quad, h, mul_pow, Complex.I_sq]

/-- Already nonzero at `(Re c,d)`, including when the two real parts agree. -/
theorem H_ne_zero {c d : ℂ} (hc : c.im ≠ 0) (hd : d.im ≠ 0) : H c d ≠ 0 := by
  intro e
  have h := congrArg (MvPolynomial.eval ![(c.re : ℂ), d]) e
  rw [eval_H, map_zero] at h
  rw [word, quad_self] at h
  norm_num [quad, elim, num, hc, hd] at h

/-- The first squared expression has degree at most eight, as does the correction term. -/
theorem totalDegree_H_le (c d : ℂ) : (H c d).totalDegree ≤ 8 := by
  unfold H word elim quad num
  repeat' first | grw [MvPolynomial.totalDegree_sub] | grw [MvPolynomial.totalDegree_add] |
    grw [MvPolynomial.totalDegree_mul] | grw [MvPolynomial.totalDegree_pow]
  have h4 : (4 : Plane).totalDegree = 0 := by
    rw [← map_ofNat (MvPolynomial.C : ℂ →+* Plane) 4, MvPolynomial.totalDegree_C]
  simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C, h4]; decide

end Erdos104.LineWord20
