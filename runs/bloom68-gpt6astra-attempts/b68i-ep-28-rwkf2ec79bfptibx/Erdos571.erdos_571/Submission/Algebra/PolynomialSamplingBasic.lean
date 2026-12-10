/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic

/-!
# Box polynomials and uniform evaluation fibers

The coefficients are indexed by `Fin a × (Fin n → Fin (d+1))`. All coefficients,
including those of the constant and the linear monomials, are free. Evaluation
at one point is surjective for every `d`; evaluation at two distinct points is
surjective for `1 ≤ d`, over every field. The proofs use only affine polynomials,
not the general interpolation development.

For finite fields, `onePoint_fiber_card` and `twoPoint_fiber_card` are exact,
division-free counts expressing uniformity of the two evaluation maps.
-/

noncomputable section

namespace Erdos571Proof.PolynomialSampling

open Finset

/-- All monomials with each of the `n` exponents at most `d`. -/
abbrev Box (n d : ℕ) := Fin n → Fin (d + 1)

/-- Variables of the coefficient space for `a` independently chosen polynomials. -/
abbrev CoefficientIndex (a n d : ℕ) := Fin a × Box n d

/-- A coefficient tuple. Uniform choice of this finite type means independent
uniform choice of every coefficient. -/
abbrev Coefficients (K : Type*) (a n d : ℕ) := CoefficientIndex a n d → K

variable {K : Type*} [Field K] {a n d : ℕ}

/-- Evaluation of a box monomial. -/
def monomialValue (m : Box n d) (z : Fin n → K) : K :=
  ∏ k, z k ^ (m k).val

/-- Simultaneous evaluation of the `a` box polynomials. -/
def evaluate (c : Coefficients K a n d) (z : Fin n → K) : Fin a → K :=
  fun i => ∑ m, c (i, m) * monomialValue m z

/-- The actual multivariate polynomial associated to one coefficient block. -/
def polynomial (c : Coefficients K a n d) (i : Fin a) : MvPolynomial (Fin n) K :=
  ∑ m, MvPolynomial.monomial
    (Finsupp.equivFunOnFinite.symm (fun k => (m k).val)) (c (i, m))

/-- The finite-sum evaluation agrees with ordinary multivariate polynomial evaluation. -/
theorem eval_polynomial (c : Coefficients K a n d) (i : Fin a) (z : Fin n → K) :
    MvPolynomial.eval z (polynomial c i) = evaluate c z i := by
  classical
  simp only [polynomial, MvPolynomial.eval_sum, MvPolynomial.eval_monomial,
    evaluate, monomialValue, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- The common zero set. When `n = 2*b`, its elements are the potential edges
between two tagged copies of `K^b`. -/
def zeroSet [Fintype K] (c : Coefficients K a n d) : Finset (Fin n → K) :=
  by
    classical
    exact Finset.univ.filter (fun z => evaluate c z = 0)

@[simp] theorem mem_zeroSet [Fintype K] (c : Coefficients K a n d) (z : Fin n → K) :
    z ∈ zeroSet c ↔ evaluate c z = 0 := by
  classical
  simp [zeroSet]

@[simp] theorem monomialValue_zero (z : Fin n → K) :
    monomialValue (0 : Box n d) z = 1 := by
  simp [monomialValue]

/-- A coefficient tuple supported on one monomial. -/
def singleCoefficient (m : Box n d) (v : Fin a → K) : Coefficients K a n d :=
  fun im => if im.2 = m then v im.1 else 0

@[simp] theorem evaluate_singleCoefficient (m : Box n d) (v : Fin a → K)
    (z : Fin n → K) (i : Fin a) :
    evaluate (singleCoefficient m v) z i = v i * monomialValue m z := by
  classical
  simp [evaluate, singleCoefficient, ite_mul]

/-- Evaluation is linear in the coefficient tuple. -/
def evaluationLinear (z : Fin n → K) :
    Coefficients K a n d →ₗ[K] (Fin a → K) where
  toFun c := evaluate c z
  map_add' c c' := by
    ext i
    simp [evaluate, add_mul, Finset.sum_add_distrib]
  map_smul' r c := by
    ext i
    simp [evaluate, Finset.mul_sum, mul_assoc]

@[simp] theorem evaluationLinear_apply (z : Fin n → K) (c : Coefficients K a n d) :
    evaluationLinear z c = evaluate c z := rfl

/-- Constants already give surjectivity at one point, including `a = 0` or `n = 0`. -/
theorem evaluation_surjective (z : Fin n → K) :
    Function.Surjective (evaluationLinear (a := a) (d := d) z) := by
  intro v
  refine ⟨singleCoefficient 0 v, ?_⟩
  ext i
  simp

/-- The exponent vector of a coordinate linear monomial. -/
def linearMonomial (hd : 1 ≤ d) (k : Fin n) : Box n d :=
  fun j => if j = k then ⟨1, by omega⟩ else 0

@[simp] theorem monomialValue_linearMonomial (hd : 1 ≤ d) (k : Fin n)
    (z : Fin n → K) : monomialValue (linearMonomial hd k) z = z k := by
  classical
  simp [monomialValue, linearMonomial, apply_ite]

/-- Two distinct points give a surjective evaluation map. A single coordinate on
which they differ and the constant monomial suffice; no field-size hypothesis. -/
theorem evaluation_pair_surjective (hd : 1 ≤ d) (x y : Fin n → K) (hxy : x ≠ y) :
    Function.Surjective ((evaluationLinear (a := a) (d := d) x).prod
      (evaluationLinear y)) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
    by_contra h
    apply hxy
    ext k
    simpa using not_not.mp (fun hk => h ⟨k, hk⟩)
  rintro ⟨u, v⟩
  let slope : Fin a → K := fun i => (u i - v i) / (x k - y k)
  let intercept : Fin a → K := fun i => u i - slope i * x k
  refine ⟨singleCoefficient 0 intercept + singleCoefficient (linearMonomial hd k) slope, ?_⟩
  apply Prod.ext
  · change evaluationLinear x
      (singleCoefficient 0 intercept + singleCoefficient (linearMonomial hd k) slope) = u
    rw [map_add]
    ext i
    simp only [Pi.add_apply, evaluationLinear_apply, evaluate_singleCoefficient,
      monomialValue_zero, mul_one, monomialValue_linearMonomial]
    dsimp [intercept]
    ring
  · change evaluationLinear y
      (singleCoefficient 0 intercept + singleCoefficient (linearMonomial hd k) slope) = v
    rw [map_add]
    ext i
    simp only [Pi.add_apply, evaluationLinear_apply, evaluate_singleCoefficient,
      monomialValue_zero, mul_one, monomialValue_linearMonomial]
    dsimp [intercept, slope]
    field_simp [sub_ne_zero.mpr hk]
    ring

open Classical in
/-- Every fiber of a surjective homomorphism of finite additive groups has the
same size. This form avoids truncated natural-number division. -/
theorem card_fiber_mul_card {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (h : H) :
    (Finset.univ.filter (fun g => f g = h)).card * Fintype.card H = Fintype.card G := by
  classical
  have heq (y : H) :
      (Finset.univ.filter (fun g => f g = y)).card =
        (Finset.univ.filter (fun g => f g = h)).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf y) (hf h)
  have ht := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset H))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simpa [heq, mul_comm] using ht.symm

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Exact one-point uniformity for all `a` independent polynomial blocks. -/
theorem onePoint_fiber_card [Fintype K] (z : Fin n → K) (v : Fin a → K) :
    (Finset.univ.filter (fun c : Coefficients K a n d => evaluate c z = v)).card *
      Fintype.card K ^ a = Fintype.card (Coefficients K a n d) := by
  classical
  simpa using card_fiber_mul_card (evaluationLinear (a := a) (d := d) z).toAddMonoidHom
    (evaluation_surjective z) v

open Classical in
/-- Exact two-point uniformity. The target values of the two polynomial tuples
are independent and each uniform in `K^a`. -/
theorem twoPoint_fiber_card [Fintype K] (hd : 1 ≤ d) (x y : Fin n → K) (hxy : x ≠ y)
    (u v : Fin a → K) :
    (Finset.univ.filter (fun c : Coefficients K a n d =>
      evaluate c x = u ∧ evaluate c y = v)).card * (Fintype.card K ^ a) ^ 2 =
        Fintype.card (Coefficients K a n d) := by
  classical
  simpa [Prod.ext_iff, pow_two] using
    card_fiber_mul_card ((evaluationLinear x).prod (evaluationLinear y)).toAddMonoidHom
      (evaluation_pair_surjective hd x y hxy) (u, v)

@[simp] theorem card_box (n d : ℕ) : Fintype.card (Box n d) = (d + 1) ^ n := by
  simp [Box]

omit [Field K] in
@[simp] theorem card_coefficients [Fintype K] (a n d : ℕ) :
    Fintype.card (Coefficients K a n d) = Fintype.card K ^ (a * (d + 1) ^ n) := by
  simp [Coefficients, CoefficientIndex]

/-- Coordinate concatenation identifies ordered pairs of `b`-tuples with `2*b`-tuples.
The two components stay ordered; they represent the two tagged sides of the host. -/
def pairPointEquiv (T : Type*) (b : ℕ) :
    ((Fin b → T) × (Fin b → T)) ≃ (Fin (2 * b) → T) :=
  (Equiv.sumArrowEquivProdArrow (Fin b) (Fin b) T).symm.trans
    (Equiv.arrowCongr
      (finSumFinEquiv.trans (Fin.castOrderIso (show b + b = 2 * b by omega)).toEquiv)
      (Equiv.refl T))

/-- The first coordinate block of the concatenated ordered pair. -/
@[simp] theorem pairPointEquiv_left {T : Type*} {b : ℕ} (x y : Fin b → T) (i : Fin b) :
    pairPointEquiv T b (x, y)
      (Fin.cast (show b + b = 2 * b by omega) (Fin.castAdd b i)) = x i := by
  simp [pairPointEquiv]

/-- The second coordinate block of the concatenated ordered pair. -/
@[simp] theorem pairPointEquiv_right {T : Type*} {b : ℕ} (x y : Fin b → T) (i : Fin b) :
    pairPointEquiv T b (x, y)
      (Fin.cast (show b + b = 2 * b by omega) (Fin.natAdd b i)) = y i := by
  simp [pairPointEquiv, -Fin.natAdd_eq_addNat]

/-- The sampled common zero set, indexed as ordered left/right pairs. -/
def zeroPairs [Fintype K] {b : ℕ} (c : Coefficients K a (2 * b) d) :
    Finset ((Fin b → K) × (Fin b → K)) := by
  classical
  exact Finset.univ.filter (fun xy => evaluate c (pairPointEquiv K b xy) = 0)

@[simp] theorem mem_zeroPairs [Fintype K] {b : ℕ}
    (c : Coefficients K a (2 * b) d) (xy : (Fin b → K) × (Fin b → K)) :
    xy ∈ zeroPairs c ↔ evaluate c (pairPointEquiv K b xy) = 0 := by
  classical
  simp [zeroPairs]

/-- Reindexing as ordered potential edges does not change the zero count. -/
@[simp] theorem zeroPairs_card [Fintype K] {b : ℕ} (c : Coefficients K a (2 * b) d) :
    (zeroPairs c).card = (zeroSet c).card := by
  classical
  apply Finset.card_equiv (pairPointEquiv K b)
  intro xy
  simp

end Erdos571Proof.PolynomialSampling
