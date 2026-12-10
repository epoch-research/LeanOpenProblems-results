import FormalConjecturesUtil

/-! # Polynomial rescaling of the vertical jet coordinate

Given `H(W,V)=0` and `U=λV`, the equation `P(W,U)=H(W,U/λ)` has exactly
the same bidegrees and remains irreducible. Its slope at a simple normalized
jet is `-λ H_W/H_V`; no factorization over the splitting field is required.
-/
noncomputable section
open Polynomial
namespace Erdos104.EulerScale

variable {K : Type*} [Field K]

def eqn (H : K[X][X]) (a : K) := H.comp (C (C a⁻¹) * X)

lemma undo (H : K[X][X]) {a : K} (ha : a ≠ 0) : eqn (eqn H a) a⁻¹ = H := by
  rw [eqn,eqn,comp_assoc]; simp only [inv_inv,mul_comp,C_comp,X_comp]
  rw [←mul_assoc,←map_mul,←map_mul,inv_mul_cancel₀ ha]; simp

/-- Vertical rescaling is an automorphism of the original bivariate ring. -/
def equiv (a : K) (ha : a ≠ 0) : K[X][X] ≃+* K[X][X] where
  toFun H := eqn H a
  invFun H := eqn H a⁻¹
  left_inv H := undo H ha
  right_inv H := by simpa using undo H (inv_ne_zero ha)
  map_add' _ _ := add_comp
  map_mul' _ _ := mul_comp .. 

lemma irreducible {H : K[X][X]} (hi : Irreducible H) {a : K} (ha : a ≠ 0) :
    Irreducible (eqn H a) := hi.map (equiv a ha)

lemma natDegree (H : K[X][X]) {a : K} (ha : a ≠ 0) : (eqn H a).natDegree = H.natDegree := by
  rw [eqn,natDegree_comp,natDegree_C_mul (by simp [ha])]; simp

lemma coeff (H : K[X][X]) (a : K) (i : ℕ) :
    (eqn H a).coeff i = (H.coeff i) * C (a⁻¹^i) := by simp only [eqn,comp_C_mul_X_coeff,map_pow]

lemma coeff_degree (H : K[X][X]) {a : K} (ha : a ≠ 0) (i : ℕ) :
    ((eqn H a).coeff i).natDegree = (H.coeff i).natDegree := by
  rw [coeff,natDegree_mul_C (pow_ne_zero _ (inv_ne_zero ha))]

lemma swap_coeff_coeff (G : K[X][X]) (i j : ℕ) :
    ((Bivariate.swap G).coeff i).coeff j = (G.coeff j).coeff i := by
  induction G using Polynomial.induction_on' with
  | add A B ha hb => simp [ha,hb]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add => simp_all
    | monomial l c =>
      simp only [Bivariate.swap_monomial_monomial, coeff_monomial]; split_ifs <;> simp_all [coeff_monomial]

lemma swap_degree (H : K[X][X]) {a : K} (ha : a ≠ 0) :
    (Bivariate.swap (eqn H a)).natDegree = (Bivariate.swap H).natDegree := by
  have le (H : K[X][X]) {a:K} : (Bivariate.swap (eqn H a)).natDegree ≤ (Bivariate.swap H).natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro i hi; ext j
    rw [swap_coeff_coeff,coeff,coeff_mul_C,←swap_coeff_coeff H i j,coeff_eq_zero_of_natDegree_lt hi]; simp
  exact (le H).antisymm (by simpa only [undo H ha] using le (eqn H a) (a:=a⁻¹))

lemma freeze (H : K[X][X]) {a : K} (ha : a ≠ 0) (y : K) :
    (eqn H a).eval (C (a*y)) = H.eval (C y) := by
  simp only [eqn,eval_comp,eval_mul,eval_C,eval_X,←map_mul,←mul_assoc,inv_mul_cancel₀ ha,one_mul]

lemma value (H : K[X][X]) {a : K} (ha : a ≠ 0) (x y : K) :
    (eqn H a).evalEval x (a*y) = H.evalEval x y := by rw [evalEval,freeze H ha]

lemma dy (H : K[X][X]) {a : K} (ha : a ≠ 0) (x y : K) :
    (eqn H a).derivative.evalEval x (a*y) = a⁻¹ * H.derivative.evalEval x y := by
  have h : (eqn H a).derivative = eqn H.derivative a * CC a⁻¹ := by
    simp only [eqn,derivative_comp,derivative_mul,derivative_C,zero_mul,zero_add,
      derivative_X,mul_one,CC]; ring
  rw [h,evalEval_mul,value _ ha,evalEval_CC,mul_comm]

lemma dx (H : K[X][X]) {a : K} (ha : a ≠ 0) (x y : K) :
    (((eqn H a).eval (C (a*y))).derivative).eval x = ((H.eval (C y)).derivative).eval x := by
  rw [freeze H ha]

/-- The actual affine root and marked derivative for a normalized jet. The left
partial is written in frozen-coordinate form; `SlopeCertificate.eval_dx` rewrites
its `dx P` evaluation to exactly this expression. -/
lemma mark (H : K[X][X]) {a : K} (ha : a ≠ 0) (x y : K) (hz : H.evalEval x y = 0)
    (hy : H.derivative.evalEval x y ≠ 0) :
    (eqn H a).evalEval x (a*y) = 0 ∧ (eqn H a).derivative.evalEval x (a*y) ≠ 0 ∧
    ((eqn H a).eval (C (a*y))).derivative.eval x + (eqn H a).derivative.evalEval x (a*y) *
      (-a * (H.eval (C y)).derivative.eval x / H.derivative.evalEval x y) = 0 := by
  rw [value _ ha,dy _ ha,dx _ ha]
  refine ⟨hz,mul_ne_zero (inv_ne_zero ha) hy,?_⟩; field_simp; ring

end Erdos104.EulerScale
