import Submission.Proof.RectangleIncidenceClocks
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Splits

/-! # Ordinary contact on the generic tangent

The tangent and its residual intersections live over a one-variable field, not
at a numerical line. Differentiating its intercept gives `dn = -r dm`.
Consequently a second contact must have abscissa `r`, and the second derivative
at `r` is `-F_y dm`. This also works for a reduced union of curves. -/
namespace Audit104.CarrierLift
noncomputable section
open Matrix IntermediateField Polynomial RectangleIncidence
abbrev Bivar (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

abbrev val₂ {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (x y : R) : R :=
  MvPolynomial.aeval ![x,y] F
abbrev Fx (F : Bivar k) := MvPolynomial.pderiv 0 F
abbrev Fy (F : Bivar k) := MvPolynomial.pderiv 1 F

def cut {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (m n : R) : R[X] :=
  val₂ F X (C m*X+C n)

theorem chain₂ {R : Type*} [CommRing R] [Algebra k R] (d : Derivation k R R)
    (F : Bivar k) (x y : R) : d (val₂ F x y) = val₂ (Fx F) x y * d x + val₂ (Fy F) x y * d y := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [val₂,Fx,Fy]
  | add p q hp hq => simp only [val₂,Fx,Fy,map_add] at *; rw [hp,hq]; ring
  | mul_X p i hp => fin_cases i <;>
      simp only [val₂,Fx,Fy,map_mul,MvPolynomial.aeval_X,Derivation.leibniz,smul_eq_mul,map_add,
        MvPolynomial.pderiv_X,Pi.single_apply] at * <;> simp_all <;> ring

theorem val₂_map {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (j : R →ₐ[k] S) (F : Bivar k) (x y : R) : j (val₂ F x y) = val₂ F (j x) (j y) := by
  rw [val₂,MvPolynomial.comp_aeval_apply]; rw [show (fun i ↦ j (![x,y] i)) = ![j x,j y] from funext fun i ↦ by fin_cases i <;> rfl]

theorem eval_cut {R : Type*} [CommRing R] [Algebra k R] (F : Bivar k) (m n t : R) :
    (cut F m n).eval t = val₂ F t (m*t+n) := by
  let j := (Polynomial.aeval t : R[X] →ₐ[R] R).restrictScalars k
  have h := val₂_map j F X (C m*X+C n)
  simpa [j,Polynomial.aeval_def,cut] using h

theorem derivative_cut (F : Bivar k) (m n : K) : (cut F m n).derivative = cut (Fx F) m n + C m*cut (Fy F) m n := by
  let d := (Polynomial.derivative' (R := K)).restrictScalars k
  have h := chain₂ d F X (C m*X+C n)
  change (cut F m n).derivative = cut (Fx F) m n*derivative X + cut (Fy F) m n*derivative (C m*X+C n) at h
  rw [derivative_X,derivative_add,derivative_C_mul_X,derivative_C,add_zero,mul_one,mul_comm (cut (Fy F) m n)] at h
  exact h

/-- The kernel of a nonzero derivation on a characteristic-zero unary field.
This is true on arbitrary algebraic covers of the parameter, not just on `k(t)`. -/
theorem unary_kernel [CharZero K] {t : K} (ht : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ K]
    (d : Derivation k K K) (hd : d t = 1) {a : K} : d a = 0 ↔ IsAlgebraic k a := by
  constructor
  · intro hz; by_contra hn
    obtain ⟨e,he⟩ := Nonstationary.exists_derivation_one hn
    have hh : e = e t • d := (LocalDeriv.eval_bijective_of_isSeparable ht).injective (by simp [hd])
    have eq := Derivation.congr_fun hh a
    simp [hz,he] at eq
  · intro ha
    have := (algebraMap k K).charZero
    have h := d.map_aeval (minpoly k a) a
    rw [minpoly.aeval,map_zero,smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (((minpoly.irreducible ha.isIntegral).separable).aeval_derivative_ne_zero (minpoly.aeval k a))

/-- Nonlinearity of the generic component forces a varying tangent slope. -/
theorem varying_slope [CharZero K] {r : K} (hr : Transcendental k r) [Algebra.IsAlgebraic k⟮r⟯ K]
    (d : Derivation k K K) (dr : d r = 1) (s : K)
    (nonlinear : ∀ m n : K, IsAlgebraic k m → IsAlgebraic k n → s ≠ m*r+n) : d (d s) ≠ 0 := by
  intro h; let m := d s; let n := s-m*r
  apply nonlinear m n ((unary_kernel hr d dr).mp h) ((unary_kernel hr d dr).mp ?_) (by unfold n; ring)
  simp [n,m,Derivation.leibniz,smul_eq_mul,h,dr]

/-- Two presentation guards on the projection of the reduced curve: finite
fibers at algebraic abscissae, and separability on a transcendental fiber. -/
structure Projection (F : Bivar k) (K : Type*) [Field K] [Algebra k K] : Prop where
  finiteAt : ∀ x y : K, IsAlgebraic k x → val₂ F x y = 0 → IsAlgebraic k y
  separableAt : ∀ x y : K, Transcendental k x → val₂ F x y = 0 → val₂ (Fy F) x y ≠ 0

structure Ordinary (P : K[X]) (r : K) : Prop where
  root : P.eval r = 0
  tangent : P.derivative.eval r = 0
  ordinary : P.derivative.derivative.eval r ≠ 0
  unique : ∀ u, P.eval u = 0 → P.derivative.eval u = 0 → u = r

/-- Derive uniqueness, contact exactly two, and dominance of **every**
intersection over the unary abscissa. No nonsingularity of the projective
closure, Hessian hypothesis, or bitangent count is assumed. -/
theorem generic_tangent [CharZero K] (F : Bivar k) (proj : Projection F K) {r s : K}
    (hr : Transcendental k r) [Algebra.IsAlgebraic k⟮r⟯ K] (onF : val₂ F r s = 0)
    (d : Derivation k K K) (dr : d r = 1) (bend : d (d s) ≠ 0) :
    let m := d s; let n := s-m*r; let P := cut F m n
    Ordinary P r ∧ ∀ u, P.eval u = 0 → Transcendental k u := by
  let m := d s; let n := s-m*r
  have line : m*r+n = s := by dsimp [n]; ring
  have dn : d n = -(d m*r) := by dsimp [n,m]; rw [map_sub,d.leibniz,dr]; simp; ring
  have trans (u : K) (eq : (cut F m n).eval u = 0) : Transcendental k u := by
    rw [eval_cut] at eq
    intro alg
    have du := (unary_kernel hr d dr).mpr alg
    have dy := (unary_kernel hr d dr).mpr (proj.finiteAt _ _ alg eq)
    rw [map_add,d.leibniz,du,dn] at dy
    have h : d m*(u-r) = 0 := by simp only [smul_eq_mul] at dy; linear_combination dy
    exact hr ((sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left bend)) ▸ alg)
  have first : val₂ (Fx F) r s + m*val₂ (Fy F) r s = 0 := by
    have h := congrArg d onF
    rw [chain₂,dr,map_zero] at h; simpa [m,mul_comm] using h
  refine ⟨⟨by rw [eval_cut,line,onF],by simpa [derivative_cut,eval_cut,line] using first,?_,?_⟩,trans⟩
  · have h := congrArg d first
    rw [map_add,d.leibniz,chain₂,chain₂,dr,map_zero] at h
    intro e
    change (cut F m n).derivative.derivative.eval r = 0 at e
    rw [derivative_cut,derivative_add,derivative_C_mul,derivative_cut,derivative_cut] at e
    simp only [eval_add,eval_mul,eval_C,eval_cut,line] at e
    apply (mul_ne_zero bend (proj.separableAt _ _ hr onF))
    change d m*val₂ (Fy F) r s = 0
    change _ + _ + (m*_+_*d m) = 0 at h
    dsimp only [m] at *; linear_combination h-e
  · intro u root tang
    change (cut F m n).eval u = 0 at root
    have tr := trans u root
    rw [eval_cut] at root
    change (cut F m n).derivative.eval u = 0 at tang
    simp only [derivative_cut,eval_add,eval_mul,eval_C,eval_cut] at tang
    have h := congrArg d root
    rw [chain₂,map_add,d.leibniz,dn,map_zero] at h
    have z : val₂ (Fy F) u (m*u+n) * d m * (u-r) = 0 := by linear_combination h - d u*tang
    exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (proj.separableAt _ _ tr root) bend))
end
end Audit104.CarrierLift
