import Submission.E101.Analysis.RidgeProfiles

/-!
# The four-direction symbol in a transverse chart

Use two of the normals as coordinates on *both* the argument and the value
space. The two coordinate tests give `U=A(x)+y B(x)` and `W=K(y)+x D(y)`.
For an oblique direction `(u,v)` take the second formal derivative in the
line parameter of `u W-v U`. It has the factors `u*v` from the coordinate
tests. The remaining factor is linear in the direction. Two transverse
oblique tests therefore give both mixed Hessian equations, everywhere.
-/

namespace E101.Ridge
open Polynomial
noncomputable section

/-- Coefficients of an infinitesimal projective field, in a common linear chart
for the base and value planes. -/
structure ProjectiveField where
  e : Plane
  M : Plane →ₗ[ℝ] Plane
  L : Plane →ₗ[ℝ] ℝ

def ProjectiveField.eval (J : ProjectiveField) (q : Plane) : Plane := J.e + J.M q + J.L q • q

/-- Pull back argument and value together. In particular the shared linear
factor of the quadratic term transforms as a covector. -/
def ProjectiveField.pullback (J : ProjectiveField) (T : Plane ≃ₗ[ℝ] Plane) : ProjectiveField where
  e := T.symm J.e
  M := T.symm.toLinearMap.comp (J.M.comp T.toLinearMap)
  L := J.L.comp T.toLinearMap

theorem ProjectiveField.eval_pullback (J : ProjectiveField) (T : Plane ≃ₗ[ℝ] Plane) (q : Plane) :
    (J.pullback T).eval q = T.symm (J.eval (T q)) := by simp [eval,pullback]

def separated (A B K D : ℝ[X]) (q : Plane) : Plane :=
  (A.eval q.1 + q.2*B.eval q.1, K.eval q.2 + q.1*D.eval q.2)

/-- Ordinary, pointwise affine-normal test, with no choice of unit vector. -/
def ObliqueTest (F : Plane → Plane) (u v : ℝ) : Prop := ∀ q : Plane, ∃ a b : ℝ, ∀ s : ℝ,
  u * (F (q+(s*u,s*v))).2 - v * (F (q+(s*u,s*v))).1 = a+s*b

private theorem cancel_factor {d x : ℝ} (hd : d ≠ 0) (h : d*x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left hd

private theorem symbol {A B K D : ℝ[X]} {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ObliqueTest (separated A B K D) u v) (x y : ℝ) :
    v*(K.derivative.derivative.eval y + x*D.derivative.derivative.eval y - 2*B.derivative.eval x) +
    u*(2*D.derivative.eval y - A.derivative.derivative.eval x - y*B.derivative.derivative.eval x) = 0 := by
  obtain ⟨a,b,hab⟩ := h (x,y)
  let Xs : ℝ[X] := C x + X * C u
  let Ys : ℝ[X] := C y + X * C v
  have e : C u*(K.comp Ys + Xs*D.comp Ys) - C v*(A.comp Xs + Ys*B.comp Xs) = C a + X*C b := by
    apply Polynomial.funext
    intro t
    simpa only [Xs,Ys,separated,eval_sub,eval_mul,eval_add,eval_comp,eval_C,eval_X,
      Prod.fst_add,Prod.snd_add] using hab t
  have de := congrArg (fun p : ℝ[X] ↦ p.derivative.derivative.eval 0) e
  simp [derivative_comp, Xs,Ys] at de
  apply cancel_factor (mul_ne_zero hu hv)
  linear_combination de

private theorem slope_eq {a b : ℝ} {P : ℝ[X]} (h : ∀ t : ℝ, a+t*b = 2*P.eval t) (t : ℝ) :
    b = 2*P.derivative.eval t := by
  have e : C a + X*C b = C 2 * P := Polynomial.funext fun t ↦ by simpa only [eval_add, eval_mul, eval_C, eval_X] using h t
  simpa using congrArg (fun p : ℝ[X] ↦ p.derivative.eval t) e

private theorem eval_of_derivative_eq {P Q : ℝ[X]} (h : ∀ x, P.derivative.eval x = Q.derivative.eval x)
    (x : ℝ) : P.eval x = P.eval 0 + (Q.eval x - Q.eval 0) := by
  have e : (P-Q).derivative = 0 := Polynomial.funext fun t ↦ by simp [h]
  have he := eq_C_of_derivative_eq_zero e
  have h₀ := congrArg (Polynomial.eval 0) he
  have hx := congrArg (Polynomial.eval x) he
  simp only [eval_sub,eval_C] at h₀ hx
  linarith

private theorem affine_of_d {P : ℝ[X]} {m : ℝ} (h : ∀ x, P.derivative.eval x = m) (x : ℝ) :
    P.eval x = P.eval 0 + x*m := by
  have e := eval_of_derivative_eq (P := P) (Q := X*C m) (fun t ↦ by simpa using h t) x
  simpa only [eval_mul, eval_X, eval_C, zero_mul, sub_zero] using e

private theorem quadratic_of_dd {P : ℝ[X]} {m : ℝ} (h : ∀ x, P.derivative.derivative.eval x = 2*m) (x : ℝ) :
    P.eval x = P.eval 0 + x*P.derivative.eval 0 + x^2*m := by
  let Q := X * C (P.derivative.eval 0) + X^2 * C m
  have e (t : ℝ) : P.derivative.eval t = Q.derivative.eval t := by
    rw [affine_of_d h t]
    simp [Q]
    ring
  have H := eval_of_derivative_eq e x
  simp [Q] at H
  linarith

private def form (a b : ℝ) : Plane →ₗ[ℝ] ℝ :=
  a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ

/-- Four actual directions suffice: the chart axes and **any** two mutually
transverse oblique directions. No prescription of their cross ratio. -/
theorem separated_projective (A B K D : ℝ[X]) {u v w z : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0) (hdet : u*z-w*v ≠ 0)
    (h₁ : ObliqueTest (separated A B K D) u v) (h₂ : ObliqueTest (separated A B K D) w z) :
    ∃ J : ProjectiveField, separated A B K D = J.eval := by
  have hess (x y : ℝ) :
      A.derivative.derivative.eval x + y*B.derivative.derivative.eval x = 2*D.derivative.eval y ∧
      K.derivative.derivative.eval y + x*D.derivative.derivative.eval y = 2*B.derivative.eval x := by
    have e := symbol hu hv h₁ x y
    have f := symbol hw hz h₂ x y
    constructor <;> apply sub_eq_zero.mp <;>
      apply cancel_factor hdet
    · linear_combination v*f-z*e
    · linear_combination u*f-w*e
  have zeroes (x y : ℝ) : B.derivative.derivative.eval x = 0 ∧ D.derivative.derivative.eval y = 0 := by
    have h := slope_eq (fun t ↦ (hess x t).1) y
    have k := slope_eq (fun t ↦ (hess t y).2) x
    constructor <;> linarith
  have hB (x : ℝ) : B.derivative.eval x = B.derivative.eval 0 := by
    simpa using affine_of_d (fun t ↦ (zeroes t 0).1) x
  have hD (y : ℝ) : D.derivative.eval y = D.derivative.eval 0 := by
    simpa using affine_of_d (fun t ↦ (zeroes 0 t).2) y
  have hA (x : ℝ) : A.derivative.derivative.eval x = 2*D.derivative.eval 0 := by simpa using (hess x 0).1
  have hK (y : ℝ) : K.derivative.derivative.eval y = 2*B.derivative.eval 0 := by simpa using (hess 0 y).2
  refine ⟨⟨(A.eval 0, K.eval 0), (form (A.derivative.eval 0) (B.eval 0)).prod
    (form (D.eval 0) (K.derivative.eval 0)), form (D.derivative.eval 0) (B.derivative.eval 0)⟩,?_⟩
  funext ⟨x,y⟩
  apply Prod.ext
  · change A.eval x + y*B.eval x = A.eval 0 + (A.derivative.eval 0*x+B.eval 0*y) +
      (D.derivative.eval 0*x+B.derivative.eval 0*y)*x
    rw [quadratic_of_dd hA x, affine_of_d hB x]; ring
  · change K.eval y + x*D.eval y = K.eval 0 + (D.eval 0*x+K.derivative.eval 0*y) +
      (D.derivative.eval 0*x+B.derivative.eval 0*y)*y
    rw [quadratic_of_dd hK y, affine_of_d hD y]; ring

end
end E101.Ridge
