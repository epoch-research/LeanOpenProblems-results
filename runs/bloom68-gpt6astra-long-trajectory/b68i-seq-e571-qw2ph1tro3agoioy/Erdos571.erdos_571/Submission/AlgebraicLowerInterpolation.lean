import Mathlib

/-!
# Elementary polynomial sampling for the random algebraic lower bound

Evaluation at `m` distinct affine points is surjective on polynomials of total degree at most
`m - 1`, over **every** field. Pairwise coordinate separators avoid a field-size hypothesis.
For a finite field, equal fibers of this linear map give the exact finite counting version of
uniform, independent evaluations. No algebraic-geometric point-count theorem is used here.
-/

namespace Erdos571.AlgebraicLower

open MvPolynomial

variable {σ ι K : Type*} [Field K]

/-- Two distinct affine points can be separated by an affine linear polynomial. -/
theorem exists_affine_separator (x y : σ → K) (hxy : x ≠ y) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := not_forall.mp (fun h => hxy (funext h))
  refine ⟨C ((x k - y k)⁻¹) * (X k - C (y k)), ?_, ?_, ?_⟩
  · calc
      _ ≤ (C ((x k - y k)⁻¹) : MvPolynomial σ K).totalDegree +
          (X k - C (y k)).totalDegree := totalDegree_mul _ _
      _ ≤ 0 + max 1 0 := Nat.add_le_add (by simp) (by
        simpa using totalDegree_sub (X k : MvPolynomial σ K) (C (y k)))
      _ = 1 := rfl
  · simp [sub_ne_zero.mpr hk]
  · simp

/-- A polynomial of degree at most `m - 1` which is `1` at one of `m` distinct points
and `0` at the others. The variable type need not be finite. -/
theorem exists_interpolation_indicator [Fintype ι] [DecidableEq ι] (x : ι → σ → K)
    (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  have hsep : ∀ j : {j : ι // j ≠ i}, ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval (x i) p = 1 ∧ eval (x j.1) p = 0 := by
    intro j
    exact exists_affine_separator (x i) (x j.1) (fun h => j.2 (hx h.symm))
  choose p hpdeg hpi hpj using hsep
  refine ⟨∏ j, p j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j, (p j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := Finset.sum_le_sum (fun j _ => hpdeg j)
      _ = Fintype.card ι - 1 := by simp [Fintype.card_subtype_compl]
  · intro j
    rw [eval_prod]
    by_cases hji : j = i
    · subst j
      simp [hpi]
    · rw [if_neg hji]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hji⟩) (hpj ⟨j, hji⟩)

/-- Multivariate interpolation at distinct points, with no restriction on the field size. -/
theorem exists_interpolating_polynomial [Fintype ι] (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ i, eval (x i) p = y i := by
  classical
  choose p hpdeg hpeval using exists_interpolation_indicator x hx
  refine ⟨∑ i, C (y i) * p i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using hpdeg i)
  · intro j
    simp [hpeval, mul_ite]

/-- Evaluation on a family of points, restricted to the bounded-total-degree subspace. -/
noncomputable def evaluationMap (d : ℕ) (x : ι → σ → K) :
    restrictTotalDegree σ K d →ₗ[K] (ι → K) where
  toFun p i := eval (x i) p.1
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

@[simp] theorem evaluationMap_apply (d : ℕ) (x : ι → σ → K)
    (p : restrictTotalDegree σ K d) (i : ι) :
    evaluationMap d x p i = eval (x i) p.1 := rfl

/-- The algebraic limited-independence input to the random polynomial construction. -/
theorem evaluationMap_surjective [Fintype ι] (d : ℕ) (x : ι → σ → K)
    (hx : Function.Injective x) (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (evaluationMap d x) := by
  intro y
  obtain ⟨p, hpdeg, hpeval⟩ := exists_interpolating_polynomial x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hpdeg.trans hd)⟩, ?_⟩
  exact funext hpeval

/-- Every fiber of a surjective homomorphism of finite additive groups has the same size.
The multiplicative form avoids division and any measure-theory conventions. -/
theorem card_fiber_mul_card_of_surjective
    {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]
    (f : A →+ B) (hf : Function.Surjective f) (y : B) :
    Nat.card {x : A // f x = y} * Nat.card B = Nat.card A := by
  classical
  simp only [Nat.card_eq_fintype_card]
  calc
    Fintype.card {x : A // f x = y} * Fintype.card B =
        ∑ _b : B, Fintype.card {x : A // f x = y} := by simp [mul_comm]
    _ = ∑ b : B, Fintype.card {x : A // f x = b} := by
      apply Finset.sum_congr rfl
      intro b _
      exact Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective hf y b)
    _ = Fintype.card A := by
      simpa only [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- Exact fiber counting for uniformly sampled bounded-degree polynomials. -/
theorem polynomial_evaluation_fiber_card [Finite σ] [Fintype ι] [Fintype K]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {p : restrictTotalDegree σ K d // evaluationMap d x p = y} *
        Fintype.card K ^ Fintype.card ι = Nat.card (restrictTotalDegree σ K d) := by
  classical
  let : Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K
  let : Fintype (restrictTotalDegree σ K d) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using
    card_fiber_mul_card_of_surjective (evaluationMap d x).toAddMonoidHom
      (evaluationMap_surjective d x hx hd) y

/-- The proportion of degree-at-most-`d` polynomials taking prescribed values at `m`
distinct points is exactly `1 / q^m`. This is the uniform finite probability calculation. -/
theorem polynomial_evaluation_proportion [Finite σ] [Fintype ι] [Fintype K]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    (Nat.card {p : restrictTotalDegree σ K d // evaluationMap d x p = y} : ℚ) /
        Nat.card (restrictTotalDegree σ K d) =
      1 / (Fintype.card K : ℚ) ^ Fintype.card ι := by
  let : Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K
  have htotal : (Nat.card (restrictTotalDegree σ K d) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hfield : (Fintype.card K : ℚ) ^ Fintype.card ι ≠ 0 := by positivity
  apply (div_eq_div_iff htotal hfield).mpr
  simpa only [one_mul, Nat.cast_mul, Nat.cast_pow] using
    congrArg (fun n : ℕ => (n : ℚ)) (polynomial_evaluation_fiber_card d x hx hd y)

/-- Simultaneously evaluate a family of polynomials. Uniform sampling of this finite
product space is the independent sampling of the individual coefficient vectors. -/
noncomputable def systemEvaluationMap {κ : Type*} (d : ℕ) (x : ι → σ → K) :
    (κ → restrictTotalDegree σ K d) →ₗ[K] (κ → ι → K) :=
  LinearMap.pi fun j => (evaluationMap d x).comp (LinearMap.proj j)

@[simp] theorem systemEvaluationMap_apply {κ : Type*} (d : ℕ) (x : ι → σ → K)
    (p : κ → restrictTotalDegree σ K d) (j : κ) (i : ι) :
    systemEvaluationMap d x p j i = eval (x i) (p j).1 := rfl

/-- Simultaneous evaluation is onto, with the same degree bound regardless of the number
of independently sampled polynomials. -/
theorem systemEvaluationMap_surjective {κ : Type*} [Fintype ι]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (systemEvaluationMap (κ := κ) d x) := by
  intro y
  choose p hp using fun j => evaluationMap_surjective d x hx hd (y j)
  exact ⟨p, funext hp⟩

/-- Exact counting for a system of independently sampled polynomials, including the
`q^(-a*m)` all-zero event used for an `m`-edge graph with `a` defining polynomials. -/
theorem polynomial_system_evaluation_fiber_card {κ : Type*}
    [Finite σ] [Fintype ι] [Fintype κ] [Fintype K]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (y : κ → ι → K) :
    Nat.card {p : κ → restrictTotalDegree σ K d // systemEvaluationMap d x p = y} *
        Fintype.card K ^ (Fintype.card κ * Fintype.card ι) =
      Nat.card (κ → restrictTotalDegree σ K d) := by
  classical
  let : Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K
  let : Fintype (restrictTotalDegree σ K d) := Fintype.ofFinite _
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ← pow_mul, Nat.mul_comm] using
    card_fiber_mul_card_of_surjective (systemEvaluationMap (κ := κ) d x).toAddMonoidHom
      (systemEvaluationMap_surjective d x hx hd) y

/-- The uniform probability of any prescribed simultaneous values is exactly `q^(-a*m)`.
It is expressed as a rational proportion of finite sample-space cardinalities. -/
theorem polynomial_system_evaluation_proportion {κ : Type*}
    [Finite σ] [Fintype ι] [Fintype κ] [Fintype K]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hd : Fintype.card ι - 1 ≤ d) (y : κ → ι → K) :
    (Nat.card {p : κ → restrictTotalDegree σ K d // systemEvaluationMap d x p = y} : ℚ) /
        Nat.card (κ → restrictTotalDegree σ K d) =
      1 / (Fintype.card K : ℚ) ^ (Fintype.card κ * Fintype.card ι) := by
  let : Finite (restrictTotalDegree σ K d) := Module.finite_of_finite K
  have htotal : (Nat.card (κ → restrictTotalDegree σ K d) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.card_pos.ne'
  have hfield : (Fintype.card K : ℚ) ^ (Fintype.card κ * Fintype.card ι) ≠ 0 := by positivity
  apply (div_eq_div_iff htotal hfield).mpr
  simpa only [one_mul, Nat.cast_mul, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ℚ))
    (polynomial_system_evaluation_fiber_card d x hx hd y)

end Erdos571.AlgebraicLower
