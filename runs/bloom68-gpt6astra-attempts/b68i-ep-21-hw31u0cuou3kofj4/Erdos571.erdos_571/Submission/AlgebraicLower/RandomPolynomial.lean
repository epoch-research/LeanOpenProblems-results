import Mathlib

/-!
# Elementary random-polynomial ingredients for the Erdős 571 lower bound

This file proves multivariate interpolation at `m` distinct points in total degree
at most `m - 1`.  In particular, no lower bound on the cardinality of the field is
needed for the interpolation lemma in the Bukh–Conlon random algebraic method.

The file does not assume or assert a Lang–Weil theorem or a graph extremal lower
bound.  All results here are elementary algebra and finite counting.
-/

namespace Erdos571Lower

open Finset MvPolynomial

section Interpolation

variable {K σ ι : Type*} [Field K] [Fintype ι]

/-- Two different points can be separated by a polynomial of total degree at most one. -/
theorem exists_linear_separator (x y : σ → K) (hxy : x ≠ y) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval x p = 1 ∧ eval y p = 0 := by
  classical
  obtain ⟨z, hz⟩ : ∃ z, x z ≠ y z := by
    by_contra! h
    exact hxy (funext h)
  refine ⟨C ((x z - y z)⁻¹) * (X z + C (-y z)), ?_, ?_, ?_⟩
  · have h := totalDegree_mul (C ((x z - y z)⁻¹)) (X z + C (-y z))
    have h' := totalDegree_add (X z : MvPolynomial σ K) (C (-y z))
    simp only [totalDegree_C, totalDegree_X, max_eq_left (Nat.zero_le 1), zero_add] at h h'
    exact h.trans h'
  · simp only [map_mul, map_add, eval_C, eval_X]
    simpa only [sub_eq_add_neg] using inv_mul_cancel₀ (sub_ne_zero.mpr hz)
  · simp

/-- A bounded-degree polynomial equal to one at one selected node and zero at the others. -/
theorem exists_point_indicator [DecidableEq ι] (x : ι → σ → K) (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  have hsep : ∀ j : {j : ι // j ≠ i}, ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ 1 ∧ eval (x i) p = 1 ∧ eval (x j) p = 0 := by
    intro j
    exact exists_linear_separator (x i) (x j) (fun h => j.property (hx h).symm)
  choose p hp using hsep
  refine ⟨∏ j, p j, ?_, ?_⟩
  · calc
      (∏ j, p j).totalDegree ≤ ∑ j, (p j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := sum_le_sum fun j _ => (hp j).1
      _ = Fintype.card ι - 1 := by simp
  · intro j
    rw [eval_prod]
    by_cases hji : j = i
    · subst j
      simp [fun j => (hp j).2.1]
    · simp only [if_neg hji]
      exact prod_eq_zero (mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i})) (hp ⟨j, hji⟩).2.2

/-- Interpolation at finitely many distinct multivariate points over any field. -/
theorem exists_interpolating_polynomial (x : ι → σ → K) (hx : Function.Injective x)
    (y : ι → K) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧ ∀ i, eval (x i) p = y i := by
  classical
  choose p hp using exists_point_indicator x hx
  refine ⟨∑ i, C (y i) * p i, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using (hp i).1)
  · intro i
    simp only [eval_sum, map_mul, eval_C, fun j => (hp j).2 i]
    simp

/-- Simultaneous evaluation on the subspace of polynomials of total degree at most `D`. -/
noncomputable def evaluationMap (D : ℕ) (x : ι → σ → K) :
    restrictTotalDegree σ K D →ₗ[K] (ι → K) where
  toFun p i := eval (x i) p.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

omit [Fintype ι] in
@[simp] theorem evaluationMap_apply (D : ℕ) (x : ι → σ → K)
    (p : restrictTotalDegree σ K D) (i : ι) :
    evaluationMap D x p i = eval (x i) p.val := rfl

/-- The evaluation map is onto as soon as `D ≥ m - 1`. -/
theorem evaluationMap_surjective (D : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ D) : Function.Surjective (evaluationMap D x) := by
  intro y
  obtain ⟨p, hp, hval⟩ := exists_interpolating_polynomial x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ D p).mpr (hp.trans hD)⟩, ?_⟩
  exact funext hval

end Interpolation

section Fibers

variable {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W]

/-- Every fiber of an onto linear map has the same cardinality; this is the
integer, division-free form of uniformity. -/
theorem card_fiber_mul_card (f : V →ₗ[K] W) (hf : Function.Surjective f) (y : W) :
    Nat.card {v : V // f v = y} * Nat.card W = Nat.card V := by
  have hker : Nat.card {v : V // f v = y} = Nat.card f.ker :=
    Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective
      (f := f.toAddMonoidHom) hf y)
  have hquot : Nat.card (V ⧸ f.ker) = Nat.card W :=
    Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv
  rw [hker, ← hquot, ← Submodule.card_eq_card_quotient_mul_card]

/-- Exact uniform sampling law, stated as a rational ratio of finite cardinalities. -/
theorem uniform_fiber_ratio [Finite V] [Finite W]
    (f : V →ₗ[K] W) (hf : Function.Surjective f) (y : W) :
    (Nat.card {v : V // f v = y} : ℚ) / Nat.card V = 1 / (Nat.card W : ℚ) := by
  have hV : (Nat.card V : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := V)).ne'
  have hW : (Nat.card W : ℚ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := W)).ne'
  apply (div_eq_div_iff hV hW).mpr
  simpa only [one_mul, Nat.cast_mul] using
    congrArg (fun n : ℕ => (n : ℚ)) (card_fiber_mul_card f hf y)

end Fibers

section FiniteFields

variable {K σ ι κ : Type*} [Field K] [Fintype K] [Finite σ] [Fintype ι]

instance finite_boundedDegree (D : ℕ) : Finite (restrictTotalDegree σ K D) :=
  Module.finite_of_finite K

omit [Finite σ] in
/-- Exact cardinality identity for the event of prescribed values at distinct points. -/
theorem card_evaluation_fiber (D : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ D) (y : ι → K) :
    Nat.card {p : restrictTotalDegree σ K D // ∀ i, eval (x i) p.val = y i} *
      Fintype.card K ^ Fintype.card ι = Nat.card (restrictTotalDegree σ K D) := by
  have h := card_fiber_mul_card (evaluationMap D x) (evaluationMap_surjective D x hx hD) y
  have he : {p : restrictTotalDegree σ K D // ∀ i, eval (x i) p.val = y i} ≃
      {p : restrictTotalDegree σ K D // evaluationMap D x p = y} :=
    Equiv.subtypeEquivRight (fun p => funext_iff.symm)
  simpa only [← Nat.card_congr he, Nat.card_fun, Nat.card_eq_fintype_card] using h

/-- The random-polynomial evaluation lemma, with no assumption `q > choose m 2`.
Sampling is uniform from the entire bounded-total-degree subspace. -/
theorem evaluation_probability (D : ℕ) (x : ι → σ → K) (hx : Function.Injective x)
    (hD : Fintype.card ι - 1 ≤ D) (y : ι → K) :
    (Nat.card {p : restrictTotalDegree σ K D // ∀ i, eval (x i) p.val = y i} : ℚ) /
      Nat.card (restrictTotalDegree σ K D) =
      1 / (Fintype.card K : ℚ) ^ Fintype.card ι := by
  have h := uniform_fiber_ratio (evaluationMap D x) (evaluationMap_surjective D x hx hD) y
  have he : {p : restrictTotalDegree σ K D // ∀ i, eval (x i) p.val = y i} ≃
      {p : restrictTotalDegree σ K D // evaluationMap D x p = y} :=
    Equiv.subtypeEquivRight (fun p => funext_iff.symm)
  simpa only [← Nat.card_congr he, Nat.card_fun, Nat.card_eq_fintype_card, Nat.cast_pow] using h

/-- Simultaneous evaluation of an arbitrary family of polynomials. -/
noncomputable def familyEvaluationMap (D : ℕ) (x : ι → σ → K) :
    (κ → restrictTotalDegree σ K D) →ₗ[K] (κ → ι → K) where
  toFun p c := evaluationMap D x (p c)
  map_add' p q := by ext c i; simp
  map_smul' a p := by ext c i; simp

omit [Fintype K] [Finite σ] in
/-- Independent uniform polynomials give jointly uniform evaluation tables. -/
theorem familyEvaluationMap_surjective (D : ℕ) (x : ι → σ → K)
    (hx : Function.Injective x) (hD : Fintype.card ι - 1 ≤ D) :
    Function.Surjective (familyEvaluationMap (κ := κ) D x) := by
  intro y
  choose p hp using fun c => evaluationMap_surjective D x hx hD (y c)
  exact ⟨p, funext hp⟩

/-- For `a` independent polynomials and `m` distinct points, any prescribed
`a × m` table of values has probability exactly `q^(-a*m)`. -/
theorem family_evaluation_probability [Fintype κ] (D : ℕ) (x : ι → σ → K)
    (hx : Function.Injective x) (hD : Fintype.card ι - 1 ≤ D) (y : κ → ι → K) :
    (Nat.card {p : κ → restrictTotalDegree σ K D //
      ∀ c i, eval (x i) (p c).val = y c i} : ℚ) /
        Nat.card (κ → restrictTotalDegree σ K D) =
      1 / (Fintype.card K : ℚ) ^ (Fintype.card ι * Fintype.card κ) := by
  have h := uniform_fiber_ratio (familyEvaluationMap (κ := κ) D x)
    (familyEvaluationMap_surjective D x hx hD) y
  have he : {p : κ → restrictTotalDegree σ K D //
      ∀ c i, eval (x i) (p c).val = y c i} ≃
      {p : κ → restrictTotalDegree σ K D // familyEvaluationMap D x p = y} :=
    Equiv.subtypeEquivRight (fun p => by simp [funext_iff, familyEvaluationMap])
  simpa only [← Nat.card_congr he, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.cast_pow, ← pow_mul] using h

end FiniteFields

end Erdos571Lower

#print axioms Erdos571Lower.exists_interpolating_polynomial
#print axioms Erdos571Lower.evaluationMap_surjective
#print axioms Erdos571Lower.evaluation_probability
#print axioms Erdos571Lower.family_evaluation_probability
