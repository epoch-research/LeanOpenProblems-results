import Submission.MotionGerm24
import Submission.MaskModel24
/-!
# Affine bivariate equations tested on bounded homogeneous seed coordinates

There is no need to make a choice of implicit polynomials on the finite
templates. Instead test their whole truncated vanishing ideal by contraction
of coefficients, then use the principal ideal only at the external level.
-/
noncomputable section
namespace Erdos101.MaskTest24
open Polynomial Filter
open Erdos101.MotionGerm24 Erdos101.MaskModel24
variable {I σ k L M : Type*} [Field k] [Field L] [Field M] [Algebra L M]
abbrev Rect (B : ℕ) := Fin (B+1) × Fin (B+1)
abbrev Bi (L : Type*) [Field L] := Polynomial (Polynomial L)

def sectionPoly {B : ℕ} (c : Rect B → L) : Bi L :=
  ∑ a, Polynomial.C (Polynomial.C (c a) * X^(a.1.val)) * X^a.2.val

theorem section_eval {B : ℕ} (c : Rect B → L) (x y : M) :
    aevalAeval x y (sectionPoly c) = ∑ a, c a • (x^a.1.val * y^a.2.val) := by
  simp only [sectionPoly,map_sum,map_mul,map_pow,aevalAeval_C,aevalAeval_Y,aeval_X,aeval_C,Algebra.smul_def,mul_assoc]

theorem section_surj (B : ℕ) (p : Bi L) (h : p.natDegree ≤ B) (hq : ∀ j ≤ B, (p.coeff j).natDegree ≤ B) :
    ∃ c : Rect B → L, sectionPoly c = p := by
  classical
  refine ⟨fun t => (p.coeff t.2).coeff t.1, ?_⟩
  change (∑ a : Fin (B+1) × Fin (B+1), _ ) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h), ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => C ((p.coeff j).coeff i) * X ^ i)]
  exact ((p.coeff j).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hq j (Nat.le_of_lt_succ j.isLt)))).symm

/-- Degree padding clears ALL powers of the affine denominator by the same
nonzero factor, including inhomogeneous equations. -/
def feature {A : Type*} [CommSemiring A] {B : ℕ} (q : Fin 3 → A) (v : Rect B) : A :=
  q 0 ^ v.1.val * q 1 ^ v.2.val * q 2 ^ (B - v.1.val) * q 2 ^ (B-v.2.val)

theorem feature_eq {B : ℕ} (q : Fin 3 → M) (hz : q 2 ≠ 0) (v : Rect B) :
    feature q v = ((q 0 / q 2)^v.1.val * (q 1 / q 2)^v.2.val) * (q 2 ^ B * q 2 ^ B) := by
  have h1 : v.1.val + (B-v.1.val) = B := Nat.add_sub_of_le (Nat.le_of_lt_succ v.1.isLt)
  have h2 : v.2.val + (B-v.2.val) = B := Nat.add_sub_of_le (Nat.le_of_lt_succ v.2.isLt)
  unfold feature
  have q1 : q 2 ^ v.1.val * q 2 ^ (B - v.1.val) = q 2 ^ B := by rw [← pow_add,h1]
  have q2 : q 2 ^ v.2.val * q 2 ^ (B - v.2.val) = q 2 ^ B := by rw [← pow_add,h2]
  conv_rhs => arg 2; lhs; rw [←q1]
  conv_rhs => arg 2; rhs; rw [←q2]
  rw [div_pow,div_pow]
  field_simp

/-- Raw homogeneous feature-equation test. It has an internal test when `q`
and `(a,b)` are given by fixed polynomial functions of spatial parameters. -/
def Covers (B : ℕ) (q : Fin 3 → M) (a b : L) : Prop :=
  ∀ c : Rect B → L, (∑ u, c u • feature q u) = 0 → ∑ u, c u * (a ^ u.1.val * b ^ u.2.val) = 0

/-- Only a principal equation of bidegrees bounded by B is required. No bound
on the degrees of GENERATORS for any family of relations pulled to the finite
level is implicit in the statement. -/
theorem covers_iff {B : ℕ} (q : Fin 3 → M) (hz : q 2 ≠ 0) (a b : L) (p : Bi L)
    (h : p.natDegree ≤ B) (hq : ∀ j ≤ B, (p.coeff j).natDegree ≤ B)
    (hker : ∀ g : Bi L, aevalAeval (q 0 / q 2) (q 1 / q 2) g = 0 ↔ p ∣ g) :
    Covers B q a b ↔ evalEval a b p = 0 := by
  let F := aevalAeval (R := L) (q 0 / q 2) (q 1 / q 2)
  let G := aevalAeval (R := L) a b
  have E c : F (sectionPoly (B:=B) c) = 0 ↔ (∑ u, c u • feature q u) = 0 := by
    rw [show F (sectionPoly c) = _ from section_eval ..]
    simp_rw [feature_eq q hz,←smul_mul_assoc,←Finset.sum_mul]
    simp [hz]
  have H (c : Rect B → L) : G (sectionPoly c) = ∑ u, c u * (a ^ u.1.val * b ^ u.2.val) := by
    exact section_eval ..
  rw [← coe_aevalAeval_eq_evalEval]
  change Covers B q a b ↔ G p = 0
  constructor
  · intro ht
    obtain ⟨c,hc⟩ := section_surj B p h hq
    have hz' : F p = 0 := (hker p).mpr dvd_rfl
    rw [← hc] at hz' ⊢
    exact (H c).trans (ht c ((E c).mp hz'))
  · intro ht c hc
    rw [← H]
    obtain ⟨s,hs⟩ := (hker _).mp ((E c).mpr hc)
    rw [hs, map_mul, ht, zero_mul]

section Homogenized
open MvPolynomial
/-- Homogeneous test certifying a miss at every function-field place. A
failure of the Internal visiting test yields an actual homogeneous equation
on the function point, without using any implicitization or division. -/
theorem miss {B : ℕ} (q : Fin 3 → M) (a b : L) (hc : ¬Covers B q a b) :
    ∃ f : MvPolynomial (Fin 3) L, f.IsHomogeneous (B+B) ∧
      MvPolynomial.aeval q f = 0 ∧ MvPolynomial.eval ![a,b,1] f ≠ 0 := by
  classical
  obtain ⟨c,hc⟩ := not_forall.mp hc
  push Not at hc
  obtain ⟨hz,ha⟩ := hc
  let f : MvPolynomial (Fin 3) L := ∑ u : Rect B, MvPolynomial.C (c u)*feature MvPolynomial.X u
  have hp (j : Fin 3) (n : ℕ) : (MvPolynomial.X (R := L) j ^ n).IsHomogeneous n := isHomogeneous_X_pow j n
  refine ⟨f,IsHomogeneous.sum _ _ _ fun i hi => ?_, ?_, ?_⟩
  · apply IsHomogeneous.C_mul
    have hh := (((hp 0 i.1.val).mul (hp 1 i.2.val)).mul (hp 2 (B-i.1.val))).mul (hp 2 (B-i.2.val))
    have H : i.1.val+i.2.val+(B-i.1.val)+(B-i.2.val)=B+B := by
      have h1 := i.1.isLt; have h2 := i.2.isLt; omega
    simpa only [H,feature] using hh
  · simpa only [f,map_sum,map_mul,feature,map_pow,MvPolynomial.aeval_C,MvPolynomial.aeval_X,Algebra.smul_def] using hz
  · simpa only [f,map_sum,map_mul,feature,map_pow,MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,one_pow,mul_one] using ha
end Homogenized

section Param
open MvPolynomial
variable {U : Ultrafilter I}

/-- The moving triple and true static affine coordinates can be any fixed
polynomial expressions in a finite spatial parameter tuple. In particular
`q` can evaluate a varying row's finite coefficient array on a single tuple
of external seed constants in the function field. -/
theorem internal_covers [Finite σ] (U : Ultrafilter I) (φ : E U k →+* L) (B : ℕ)
    (q : Fin 3 → MvPolynomial σ M) (a b : MvPolynomial σ L) :
    Internal U (fun x => Covers B (fun j => MvPolynomial.eval (algebraMap L M ∘ φ ∘ x) (q j))
      (MvPolynomial.eval (φ ∘ x) a) (MvPolynomial.eval (φ ∘ x) b)) := by
  apply (internal_visiting φ (fun v : Rect B => feature q v) (fun v => a^v.1.val * b^v.2.val)).congr
  intro x
  simp [Covers,feature]
end Param
end Erdos101.MaskTest24
