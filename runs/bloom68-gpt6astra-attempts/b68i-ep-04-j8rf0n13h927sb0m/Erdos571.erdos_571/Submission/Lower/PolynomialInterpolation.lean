import Mathlib

/-!
A verified elementary part of the random-algebraic lower-bound route.
These declarations do not import Submission.Spec and do not assume the graph lower bound.
The interpolation lemma has no lower bound on the field cardinality.
-/

open scoped BigOperators
open MvPolynomial Finset

namespace Erdos571LowerAudit

variable {K σ : Type*} [Field K]

/-- Distinct affine points can be separated by a degree-at-most-one polynomial. -/
theorem exists_linear_separator {x y : σ → K} (hxy : x ≠ y) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  classical
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
  refine ⟨C ((x k - y k)⁻¹) * (X k - C (y k)), ?_, ?_, ?_⟩
  · calc
      _ ≤ (C ((x k - y k)⁻¹) : MvPolynomial σ K).totalDegree +
          (X k - C (y k) : MvPolynomial σ K).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + 1 := Nat.add_le_add (by simp) (by
        simpa using totalDegree_sub_C_le (X k : MvPolynomial σ K) (y k))
      _ = 1 := by omega
  · simp [sub_ne_zero.mpr hk]
  · simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A delta interpolant at one node, of degree at most the number of other nodes. -/
theorem exists_delta_polynomial (x : ι → σ → K) (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  have hsep (j : {j : ι // j ≠ i}) :=
    exists_linear_separator (hx.ne (Ne.symm j.property))
  choose P hPdeg hPself hPother using hsep
  refine ⟨∏ j, P j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j, (P j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := sum_le_sum fun j _ => hPdeg j
      _ = Fintype.card ι - 1 := by
        simp [Fintype.card_subtype_compl]
  · intro j
    rw [eval_prod]
    by_cases hji : j = i
    · subst j
      simp only [ite_true]
      exact prod_eq_one fun k _ => hPself k
    · simp only [if_neg hji]
      exact prod_eq_zero (mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i})) (hPother ⟨j, hji⟩)

/-- Arbitrary values at `t` distinct affine points are interpolated in total degree at most `t-1`.
There is no hypothesis that the field is large, or even finite. -/
theorem exists_interpolating_polynomial (x : ι → σ → K) (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ i, eval (x i) p = y i := by
  classical
  choose P hPdeg hPeval using exists_delta_polynomial x hx
  refine ⟨∑ i, C (y i) * P i, ?_, ?_⟩
  · apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    calc
      _ ≤ (C (y i) : MvPolynomial σ K).totalDegree + (P i).totalDegree :=
        totalDegree_mul _ _
      _ ≤ Fintype.card ι - 1 := by simpa using hPdeg i
  · intro i
    simp only [eval_sum, map_mul, eval_C, hPeval]
    simp

/-- Evaluation at an injective tuple of points is onto on bounded-degree polynomials. -/
theorem bounded_evaluation_surjective (x : ι → σ → K) (hx : Function.Injective x)
    {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (fun p : restrictTotalDegree σ K d => fun i => eval (x i) p.1) := by
  intro y
  obtain ⟨p, hp, hpy⟩ := exists_interpolating_polynomial x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hp.trans hd)⟩, ?_⟩
  exact funext hpy

/-- All fibers of a surjective homomorphism of finite additive groups have equal size. -/
theorem fiber_card_mul_eq {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    [DecidableEq B] (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    (Finset.univ.filter fun x => f x = y).card * Fintype.card B = Fintype.card A := by
  classical
  have hconst (z : B) := AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  have hsum := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset A)
    (Finset.univ : Finset B) f
  simpa only [hconst, sum_const, card_univ, nsmul_eq_mul, mem_univ, filter_true,
    mul_comm, Nat.cast_id] using hsum

noncomputable instance boundedPolynomialFintype [Finite σ] [Finite K] (d : ℕ) :
    Fintype (restrictTotalDegree σ K d) :=
  have : Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K
  Fintype.ofFinite _

/-- An exact, division-free form of the random-polynomial independence lemma.
For any prescribed values at `t` distinct points, the proportion of degree-`d` polynomials
attaining them is `|K|^(-t)`. This is the cardinal identity behind that probability. -/
theorem bounded_evaluation_fiber_card [Finite σ] [Fintype K] [DecidableEq K]
    (x : ι → σ → K) (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d)
    (y : ι → K) :
    (Finset.univ.filter fun p : restrictTotalDegree σ K d =>
      (fun i => eval (x i) p.1) = y).card * Fintype.card K ^ Fintype.card ι =
      Fintype.card (restrictTotalDegree σ K d) := by
  classical
  let f : restrictTotalDegree σ K d →ₗ[K] (ι → K) :=
    (LinearMap.pi fun i => (aeval (x i)).toLinearMap).comp
      (restrictTotalDegree σ K d).subtype
  have hf : Function.Surjective f := bounded_evaluation_surjective x hx hd
  have heq : (f.toAddMonoidHom : restrictTotalDegree σ K d → (ι → K)) =
      (fun p i => eval (x i) p.1) := by
    funext p i
    rfl
  have h := fiber_card_mul_eq f.toAddMonoidHom hf y
  rw [heq] at h
  simpa only [Fintype.card_fun] using h

#print axioms exists_linear_separator
#print axioms exists_delta_polynomial
#print axioms exists_interpolating_polynomial
#print axioms bounded_evaluation_surjective
#print axioms fiber_card_mul_eq
#print axioms bounded_evaluation_fiber_card

end Erdos571LowerAudit
