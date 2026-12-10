import FormalConjecturesUtil

/-!
# Bounded-degree multivariate interpolation

For an injective finite family of points over a field, products of affine linear
separators give point indicators of total degree at most the number of points
minus one. Their linear combinations interpolate arbitrary prescribed values.
Consequently, evaluation on the subspace of bounded-total-degree polynomials is
surjective once the degree bound is at least this number.

All results are in `Erdos571Proof`. No finiteness assumption on the field is
needed for interpolation.
-/

namespace Erdos571Proof

open MvPolynomial

variable {K σ ι : Type*}

private theorem exists_separating_coordinate (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    ∃ s : σ, x i s ≠ x j s := by
  by_contra! h
  exact hij (hx (funext h))

variable [Field K]

/-- A normalized affine linear polynomial separating two distinct indexed points. -/
noncomputable def interpolationFactor (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) : MvPolynomial σ K :=
  let s := Classical.choose (exists_separating_coordinate x hx hij)
  (X s - C (x j s)) * C ((x i s - x j s)⁻¹)

/-- Each factor used in interpolation has total degree at most one. -/
theorem totalDegree_interpolationFactor_le (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    (interpolationFactor x hx hij).totalDegree ≤ 1 := by
  unfold interpolationFactor
  calc
    _ ≤ (X _ - C _ : MvPolynomial σ K).totalDegree + (C _).totalDegree :=
      totalDegree_mul _ _
    _ ≤ 1 := by
      simpa only [totalDegree_C, add_zero, totalDegree_X] using
        (totalDegree_sub_C_le (X (Classical.choose
          (exists_separating_coordinate x hx hij)) : MvPolynomial σ K) _)

@[simp]
theorem eval_interpolationFactor_left (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    eval (x i) (interpolationFactor x hx hij) = 1 := by
  have hs := Classical.choose_spec (exists_separating_coordinate x hx hij)
  simp [interpolationFactor, sub_ne_zero.mpr hs]

@[simp]
theorem eval_interpolationFactor_right (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hij : i ≠ j) :
    eval (x j) (interpolationFactor x hx hij) = 0 := by
  simp [interpolationFactor]

variable [Fintype ι]

/-- The product of the normalized separators against all other indexed points. -/
noncomputable def pointIndicator (x : ι → σ → K)
    (hx : Function.Injective x) (i : ι) : MvPolynomial σ K := by
  classical
  exact ∏ j : {j : ι // j ≠ i}, interpolationFactor x hx j.property.symm

/-- An indicator has degree at most the number of other points. -/
theorem totalDegree_pointIndicator_le (x : ι → σ → K)
    (hx : Function.Injective x) (i : ι) :
    (pointIndicator x hx i).totalDegree ≤ Fintype.card ι - 1 := by
  classical
  have hcard : Fintype.card {j : ι // j ≠ i} ≤ Fintype.card ι - 1 := by
    have := Fintype.card_subtype_lt (p := fun j : ι => j ≠ i) (x := i) (by simp)
    omega
  calc
    _ ≤ ∑ j : {j : ι // j ≠ i},
        (interpolationFactor x hx j.property.symm).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 :=
      Finset.sum_le_sum fun j _ => totalDegree_interpolationFactor_le x hx j.property.symm
    _ = Fintype.card {j : ι // j ≠ i} := by simp
    _ ≤ Fintype.card ι - 1 := hcard

@[simp]
theorem eval_pointIndicator_self (x : ι → σ → K)
    (hx : Function.Injective x) (i : ι) :
    eval (x i) (pointIndicator x hx i) = 1 := by
  classical
  simp [pointIndicator]

/-- The indicator of `i` vanishes at every other indexed point. -/
theorem eval_pointIndicator_of_ne (x : ι → σ → K)
    (hx : Function.Injective x) {i j : ι} (hji : j ≠ i) :
    eval (x j) (pointIndicator x hx i) = 0 := by
  classical
  rw [pointIndicator, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i}))
    (eval_interpolationFactor_right x hx hji.symm)

/-- Point indicators evaluate to the Kronecker delta. -/
theorem eval_pointIndicator [DecidableEq ι] (x : ι → σ → K)
    (hx : Function.Injective x) (i j : ι) :
    eval (x j) (pointIndicator x hx i) = if j = i then 1 else 0 := by
  classical
  split_ifs with hji
  · subst j
    exact eval_pointIndicator_self x hx i
  · exact eval_pointIndicator_of_ne x hx hji

/-- An explicit polynomial interpolating the values `y` at the points `x`. -/
noncomputable def interpolate (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) : MvPolynomial σ K :=
  ∑ i, C (y i) * pointIndicator x hx i

/-- The interpolating polynomial has total degree at most `card ι - 1`.
This also holds for the empty family, where the polynomial is zero. -/
theorem totalDegree_interpolate_le (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) :
    (interpolate x hx y).totalDegree ≤ Fintype.card ι - 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  calc
    _ ≤ (C (y i) : MvPolynomial σ K).totalDegree + (pointIndicator x hx i).totalDegree :=
      totalDegree_mul _ _
    _ = (pointIndicator x hx i).totalDegree := by simp
    _ ≤ Fintype.card ι - 1 := totalDegree_pointIndicator_le x hx i

@[simp]
theorem eval_interpolate (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) (i : ι) :
    eval (x i) (interpolate x hx y) = y i := by
  classical
  simp [interpolate, eval_pointIndicator]

/-- Multivariate interpolation on an arbitrary finite injective family of points. -/
theorem exists_interpolating_polynomial (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧ ∀ i, eval (x i) p = y i :=
  ⟨interpolate x hx y, totalDegree_interpolate_le x hx y, eval_interpolate x hx y⟩

/-- A convenient weaker degree bound, also covering empty index types. -/
theorem exists_interpolating_polynomial_card (x : ι → σ → K)
    (hx : Function.Injective x) (y : ι → K) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι ∧ ∀ i, eval (x i) p = y i := by
  obtain ⟨p, hp, he⟩ := exists_interpolating_polynomial x hx y
  exact ⟨p, hp.trans (Nat.sub_le _ _), he⟩

/-- Simultaneous evaluation as a linear map on bounded-total-degree polynomials. -/
noncomputable def boundedEvaluation (x : ι → σ → K) (d : ℕ) :
    restrictTotalDegree σ K d →ₗ[K] (ι → K) :=
  (LinearMap.pi fun i => (aeval (x i)).toLinearMap).comp
    (restrictTotalDegree σ K d).subtype

omit [Fintype ι] in
@[simp]
theorem boundedEvaluation_apply (x : ι → σ → K) (d : ℕ)
    (p : restrictTotalDegree σ K d) (i : ι) :
    boundedEvaluation x d p i = eval (x i) (p : MvPolynomial σ K) := by
  simp [boundedEvaluation, aeval_eq_eval]

/-- Evaluation is onto as soon as the degree bound is at least `card ι - 1`. -/
theorem boundedEvaluation_surjective (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (boundedEvaluation x d) := by
  intro y
  obtain ⟨p, hp, he⟩ := exists_interpolating_polynomial x hx y
  refine ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hp.trans hd)⟩, ?_⟩
  ext i
  exact he i

/-- The slightly weaker threshold `card ι ≤ d` is often convenient. -/
theorem boundedEvaluation_surjective_of_card_le (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι ≤ d) :
    Function.Surjective (boundedEvaluation x d) :=
  boundedEvaluation_surjective x hx ((Nat.sub_le _ _).trans hd)

/-- Under the interpolation degree bound, evaluation has full range. -/
theorem boundedEvaluation_range_eq_top (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    (boundedEvaluation x d).range = ⊤ :=
  LinearMap.range_eq_top.mpr (boundedEvaluation_surjective x hx hd)

/-- The evaluation map has full rank: the number of interpolation points.
No finiteness assumption on the variable type is required for this conclusion. -/
theorem finrank_boundedEvaluation_range (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (boundedEvaluation x d).range = Fintype.card ι := by
  rw [boundedEvaluation_range_eq_top x hx hd, finrank_top, Module.finrank_pi]

omit [Fintype ι] in
/-- Equality of evaluation vectors is equivalent to the pointwise conditions. -/
theorem boundedEvaluation_eq_iff (x : ι → σ → K) (d : ℕ)
    (p : restrictTotalDegree σ K d) (y : ι → K) :
    boundedEvaluation x d p = y ↔ ∀ i, eval (x i) (p : MvPolynomial σ K) = y i := by
  simp only [funext_iff, boundedEvaluation_apply]

omit [Fintype ι] in
@[simp]
theorem mem_boundedEvaluation_ker (x : ι → σ → K) (d : ℕ)
    (p : restrictTotalDegree σ K d) :
    p ∈ (boundedEvaluation x d).ker ↔
      ∀ i, eval (x i) (p : MvPolynomial σ K) = 0 := by
  rw [LinearMap.mem_ker, boundedEvaluation_eq_iff]
  rfl

/-- Every fiber of evaluation is equivalent to its kernel, by translation.
This equivalence does not require the field or the variable type to be finite. -/
noncomputable def evaluationFiberEquivKer (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    {p : restrictTotalDegree σ K d // ∀ i, eval (x i) (p : MvPolynomial σ K) = y i} ≃
      (boundedEvaluation x d).ker :=
  (Equiv.subtypeEquivRight fun p => (boundedEvaluation_eq_iff x d p y).symm).trans
    (AddMonoidHom.fiberEquivKerOfSurjective
      (f := (boundedEvaluation x d).toAddMonoidHom)
      (boundedEvaluation_surjective x hx hd) y)

/-- All evaluation fibers have the same natural cardinality as the kernel. -/
theorem natCard_evaluation_fiber_eq_kernel (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {p : restrictTotalDegree σ K d //
      ∀ i, eval (x i) (p : MvPolynomial σ K) = y i} =
        Nat.card (boundedEvaluation x d).ker :=
  Nat.card_congr (evaluationFiberEquivKer x hx hd y)

section FiniteVariables

variable [Finite σ]

/-- Rank-nullity for bounded-degree evaluation, with its full rank made explicit. -/
theorem finrank_boundedEvaluation_ker_add_card (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (boundedEvaluation x d).ker + Fintype.card ι =
      Module.finrank K (restrictTotalDegree σ K d) := by
  have h := (boundedEvaluation x d).finrank_range_add_finrank_ker
  rw [finrank_boundedEvaluation_range x hx hd] at h
  simpa only [Nat.add_comm] using h

/-- The dimension of the space of bounded-degree polynomials vanishing at all points. -/
theorem finrank_boundedEvaluation_ker (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Module.finrank K (boundedEvaluation x d).ker =
      Module.finrank K (restrictTotalDegree σ K d) - Fintype.card ι := by
  have h := finrank_boundedEvaluation_ker_add_card x hx hd
  omega

/-- The number of independent interpolation conditions is no larger than the
space of coefficients. -/
theorem card_le_finrank_restrictTotalDegree (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Fintype.card ι ≤ Module.finrank K (restrictTotalDegree σ K d) := by
  have h := finrank_boundedEvaluation_ker_add_card x hx hd
  omega

variable [Fintype K]

/-- Exact cardinality of any evaluation fiber over a finite field. -/
theorem natCard_evaluation_fiber_eq_pow (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {p : restrictTotalDegree σ K d //
      ∀ i, eval (x i) (p : MvPolynomial σ K) = y i} =
        Fintype.card K ^ (Module.finrank K (restrictTotalDegree σ K d) - Fintype.card ι) := by
  rw [natCard_evaluation_fiber_eq_kernel x hx hd y,
    Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card,
    finrank_boundedEvaluation_ker x hx hd]

/-- Each value vector occurs equally often: the size of one fiber times the
number of value vectors is the number of bounded-degree polynomials. -/
theorem natCard_evaluation_fiber_mul_card (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card {p : restrictTotalDegree σ K d //
      ∀ i, eval (x i) (p : MvPolynomial σ K) = y i} *
        Fintype.card K ^ Fintype.card ι = Nat.card (restrictTotalDegree σ K d) := by
  rw [natCard_evaluation_fiber_eq_kernel x hx hd y]
  calc
    _ = Fintype.card K ^ Module.finrank K (boundedEvaluation x d).ker *
        Fintype.card K ^ Fintype.card ι := by
      rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
    _ = Fintype.card K ^ Module.finrank K (restrictTotalDegree σ K d) := by
      rw [← pow_add, finrank_boundedEvaluation_ker_add_card x hx hd]
    _ = Nat.card (restrictTotalDegree σ K d) := by
      rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]

/-- In particular, the exact counting identity for simultaneous vanishing. -/
theorem natCard_vanishing_mul_card (x : ι → σ → K)
    (hx : Function.Injective x) {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Nat.card {p : restrictTotalDegree σ K d //
      ∀ i, eval (x i) (p : MvPolynomial σ K) = 0} *
        Fintype.card K ^ Fintype.card ι = Nat.card (restrictTotalDegree σ K d) := by
  simpa only [Pi.zero_apply] using natCard_evaluation_fiber_mul_card x hx hd (0 : ι → K)

end FiniteVariables

end Erdos571Proof
