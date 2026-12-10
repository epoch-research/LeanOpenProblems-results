import Submission.LineQuartic

/-! # Chord correspondence on circles of arbitrary radius

Isotropic coordinates: points of the reference circle are `(x, R/x)` for nonzero
complex `x`, where `R` is the squared radius. A third point is `(p,P)`. We assume
`p ≠ 0`, `p*P ≠ R`; the correspondence between its two companion sites is symmetric
biquadratic, with one exceptional rank-two family.
-/
noncomputable section
open Polynomial
namespace Erdos104.RadiusPair

variable {K : Type*} [CommRing K]

def A (R p P t : K) := -(P*t-R)*(P*R*p-P*(R-1)*t-R)
def B (R p P t : K) := R*(p-t)*(P*t-R)*(P*p+R-2)
def C₀ (R p P t : K) := R^2*(t-p)*((P*p-1)*t+(1-R)*p)

def F (R p P x t : K) := A R p P t * x^2 + B R p P t * x + C₀ R p P t

def poly (R p P t : K) : K[X] := C (A R p P t)*X^2 + C (B R p P t)*X + C (C₀ R p P t)

lemma poly_eval (R p P x t : K) : (poly R p P t).eval x = F R p P x t := by simp [poly,F]
lemma F_swap (R p P x t : K) : F R p P x t = F R p P t x := by unfold F A B C₀; ring
lemma F_alt (R p P x t : K) : F R p P x t =
    R*x*t*(R-p*P)^2 - R*(x+t)*(R-p*P)*(R*(x+t-p)-P*x*t) + (R-1)*(R*(x+t-p)-P*x*t)^2 := by
  unfold F A B C₀; ring
lemma F_self (R p P x : K) : F R p P x p = -(p*P-R)^2*x^2 := by unfold F A B C₀; ring
lemma F_zero (R p P y : K) : F R p P y 0 = R^2*(y-p)*((p*P-1)*y+(1-R)*p) := by unfold F A B C₀; ring

def delta (R p P t : K) := (p-t)*(P*t-R)*(P*p*t-P*t^2-R*p+R*t-4*t)
lemma disc_factor (R p P t : K) : (B R p P t)^2 - 4*(A R p P t)*(C₀ R p P t) =
    (R*(p*P-R))^2 * delta R p P t := by unfold A B C₀ delta; ring
lemma A_self (R p P : K) : A R p P p = -(p*P-R)^2 := by unfold A; ring

section maps
variable {L : Type*} [CommRing L] (f : K →+* L)
@[simp] lemma map_A (R p P t : K) : f (A R p P t) = A (f R) (f p) (f P) (f t) := by simp [A]
@[simp] lemma map_B (R p P t : K) : f (B R p P t) = B (f R) (f p) (f P) (f t) := by simp [B,map_ofNat]
@[simp] lemma map_C₀ (R p P t : K) : f (C₀ R p P t) = C₀ (f R) (f p) (f P) (f t) := by simp [C₀]
@[simp] lemma map_delta (R p P t : K) : f (delta R p P t) = delta (f R) (f p) (f P) (f t) := by simp [delta,map_ofNat]
@[simp] lemma map_F (R p P x t : K) : f (F R p P x t) = F (f R) (f p) (f P) (f x) (f t) := by simp [F]
@[simp] lemma map_poly (R p P t : K) : (poly R p P t).map f = poly (f R) (f p) (f P) (f t) := by simp only [poly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X]; rw [map_A,map_B,map_C₀]
end maps

lemma det_nonzero_formula (R p P : K) :
    let M : Matrix (Fin 3) (Fin 3) K := !![
      R^2*(R-1)*p^2, -(P*p+R-2)*R^2*p, (P*p-1)*R^2;
      -(P*p+R-2)*R^2*p, (P*p+R-2)*R*(P*p+R), -(P*p+R-2)*P*R;
      (P*p-1)*R^2, -(P*p+R-2)*P*R, P^2*(R-1)]
    M.det = R^3*(p*P-R)^3*(p*P+R-2) := by simp [Matrix.det_fin_three]; ring

/-- Coefficients at a coordinate parameter map by a Veronese matrix. -/
def mat (R p P : K) : Matrix (Fin 3) (Fin 3) K := !![
      R^2*(R-1)*p^2, -(P*p+R-2)*R^2*p, (P*p-1)*R^2;
      -(P*p+R-2)*R^2*p, (P*p+R-2)*R*(P*p+R), -(P*p+R-2)*P*R;
      (P*p-1)*R^2, -(P*p+R-2)*P*R, P^2*(R-1)]

lemma mulVec_mat (R p P x : K) : (mat R p P).mulVec ![1,x,x^2] = ![C₀ R p P x, B R p P x, A R p P x] := by
  funext i; fin_cases i <;> simp [mat,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,A,B,C₀] <;> ring

lemma recover {K : Type*} [Field K] {R p P x y c : K} (hR : R ≠ 0) (hn : p*P ≠ R) (hg : p*P+R ≠ 2)
    (h0 : C₀ R p P x = c*C₀ R p P y) (h1 : B R p P x = c*B R p P y) (h2 : A R p P x = c*A R p P y) : x=y := by
  have hd : IsUnit (mat R p P).det := by
    rw [isUnit_iff_ne_zero,show (mat R p P).det =_ from det_nonzero_formula R p P]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ (sub_ne_zero.mpr hn))) (sub_ne_zero.mpr hg)
  have h : (mat R p P).mulVec ![1,x,x^2] = (mat R p P).mulVec (c • ![1,y,y^2]) := by
    rw [Matrix.mulVec_smul,mulVec_mat,mulVec_mat]; funext i; fin_cases i <;> simp [h0,h1,h2]
  replace h := Matrix.mulVec_injective_of_det_ne_zero hd.ne_zero h
  have hc : 1=c := by simpa using congrFun h 0
  subst c; simpa using congrFun h 1

/-- Exceptional family parametrized by Möbius maps on squared angular coordinates. -/
lemma exceptional_F (R p P x t : K) (h : P*p+R=2) :
    p^2*F R p P x t = (R-1)*(R^2*p^4 -R^2*p^2*(x^2+t^2)+(2-R)^2*x^2*t^2) := by
  have hr : R=2-P*p := by linear_combination h
  rw [hr]; unfold F A B C₀; ring

/-- A root of a general biquadratic chord equation at another site. -/
def Delta {E : Type*} [Field E] (R p P : E) : E[X] := delta (C R) (C p) (C P) X

@[simp] lemma Delta_eval {E : Type*} [Field E] (R p P z : E) : (Delta R p P).eval z = delta R p P z := by
  exact (map_delta (evalRingHom z) ..).trans (by simp)

private lemma Delta_simple {E : Type*} [Field E] [CharZero E] {R p P : E} (hp : p ≠ 0) (hn : p*P ≠ R) :
    (Delta R p P).eval p=0 ∧ (derivative (Delta R p P)).eval p ≠ 0 := by
  constructor; · simp [delta]
  have hh : P*p-R ≠ 0 := sub_ne_zero.mpr (by simpa only [mul_comm] using hn)
  have he : P*p*p-P*p^2-4*p = -4*p := by ring
  simp [Delta,delta,derivative_mul,he,sub_ne_zero.mpr (sub_ne_zero.mp hh).symm,hp]

abbrev rf (E : Type*) [Field E] := RatFunc E

lemma delta_nonsquare {E : Type*} [Field E] [CharZero E] {R p P : E} (hp : p≠0) (hn : p*P≠R) :
    ∀a : RatFunc E, a^2 ≠ algebraMap E[X] (RatFunc E) (Delta R p P) :=
  Erdos104.LineQuartic.not_sq_of_simple p (Delta_simple hp hn).1 (Delta_simple hp hn).2

lemma prod_nonsquare {E : Type*} [Field E] [CharZero E] {R p P q Q : E}
    (hq : q≠0) (hn : q*Q ≠ R) (hpq : delta R p P q ≠ 0) :
    ∀a : RatFunc E, a^2 ≠ algebraMap E[X] (RatFunc E) (Delta R p P * Delta R q Q) := by
  obtain ⟨hz,hd⟩ := Delta_simple hq hn
  apply Erdos104.LineQuartic.not_sq_of_simple q
  · simp [hz]
  · simpa [derivative_mul,hz] using mul_ne_zero hpq hd

end Erdos104.RadiusPair
