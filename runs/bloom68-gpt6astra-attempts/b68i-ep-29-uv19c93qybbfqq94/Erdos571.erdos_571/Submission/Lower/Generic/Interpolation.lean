import Mathlib

/-!
Elementary interpolation for the random-algebraic lower-bound method.
This file proves no extremal-graph theorem and assumes no point-counting theorem.
All statements below are over an arbitrary field; no lower bound on its order is needed.
-/

open scoped BigOperators
open MvPolynomial

namespace Submission.Lower.Generic

variable {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- At any one of finitely many distinct points, a polynomial of degree at most
`card ι - 1` can be one there and zero at all the other points. -/
theorem exists_delta_polynomial (x : ι → σ → K) (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) p = if j = i then 1 else 0 := by
  classical
  have hsep : ∀ j : {j : ι // j ≠ i}, ∃ k : σ, x i k ≠ x j.val k := by
    intro j
    by_contra! h
    exact j.property (hx (funext h)).symm
  choose k hk using hsep
  let L (j : {j : ι // j ≠ i}) : MvPolynomial σ K :=
    C ((x i (k j) - x j.val (k j))⁻¹) * (X (k j) - C (x j.val (k j)))
  have hLi (j : {j : ι // j ≠ i}) : eval (x i) (L j) = 1 := by
    simp only [L, eval_mul, eval_C, eval_sub, eval_X]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (hk j))
  have hLj (j : {j : ι // j ≠ i}) : eval (x j.val) (L j) = 0 := by
    simp [L]
  have hLd (j : {j : ι // j ≠ i}) : (L j).totalDegree ≤ 1 := by
    calc
      (L j).totalDegree ≤
          (C ((x i (k j) - x j.val (k j))⁻¹) : MvPolynomial σ K).totalDegree +
          (X (k j) - C (x j.val (k j)) : MvPolynomial σ K).totalDegree :=
        totalDegree_mul _ _
      _ ≤ 0 + 1 := by
        gcongr
        · simp
        · exact (totalDegree_sub_C_le _ _).trans_eq (totalDegree_X _)
      _ = 1 := by rfl
  refine ⟨∏ j, L j, ?_, ?_⟩
  · calc
      (∏ j, L j).totalDegree ≤ ∑ j, (L j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := Finset.sum_le_sum fun j _ => hLd j
      _ = Fintype.card ι - 1 := by simp [Fintype.card_subtype_compl]
  · intro j
    rw [eval_prod]
    by_cases hji : j = i
    · subst j
      simp [hLi]
    · rw [if_neg hji]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i}))
        (hLj ⟨j, hji⟩)

/-- Arbitrary values on `m` distinct points can be interpolated in total degree
at most `m-1`, over any field, including small finite fields. -/
theorem exists_interpolating_polynomial (x : ι → σ → K) (hx : Function.Injective x)
    (y : ι → K) :
    ∃ p : MvPolynomial σ K,
      p.totalDegree ≤ Fintype.card ι - 1 ∧ ∀ i, eval (x i) p = y i := by
  classical
  choose p hp heval using exists_delta_polynomial x hx
  refine ⟨∑ i, C (y i) * p i, ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (totalDegree_mul _ _).trans (by simpa using hp i)
  · intro j
    simp [heval]

/-- The bounded-degree evaluation map is surjective once its degree bound is
at least `m-1`; this is the exact input for uniform finite evaluation counts. -/
theorem bounded_eval_surjective (x : ι → σ → K) (hx : Function.Injective x)
    {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective
      (fun p : restrictTotalDegree σ K d => fun i => eval (x i) p.val) := by
  intro y
  obtain ⟨p, hp, h⟩ := exists_interpolating_polynomial x hx y
  exact ⟨⟨p, (mem_restrictTotalDegree σ d p).mpr (hp.trans hd)⟩, funext h⟩

/-- Evaluation restricted to the finite-dimensional polynomial space. -/
noncomputable def boundedEval (x : ι → σ → K) (d : ℕ) :
    restrictTotalDegree σ K d →ₗ[K] (ι → K) where
  toFun p i := eval (x i) p.val
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp

/-- Exact counting version of bounded-point independence: every prescribed
value vector has the same number of polynomial preimages. No probability
infrastructure, field-size condition, or asymptotic estimate is involved. -/
theorem card_bounded_polynomials_eq_mul_fiber [Finite σ] [Fintype K]
    (x : ι → σ → K) (hx : Function.Injective x) {d : ℕ}
    (hd : Fintype.card ι - 1 ≤ d) (y : ι → K) :
    Nat.card (restrictTotalDegree σ K d) =
      Fintype.card K ^ Fintype.card ι *
        Nat.card {p : restrictTotalDegree σ K d // ∀ i, eval (x i) p.val = y i} := by
  classical
  let P := restrictTotalDegree σ K d
  let : Finite P := Module.finite_of_finite K
  let : Fintype P := Fintype.ofFinite P
  let f := (boundedEval x d).toAddMonoidHom
  have hf : Function.Surjective f := bounded_eval_surjective x hx hd
  have hfib (z : ι → K) :
      Fintype.card {p : P // f p = z} = Fintype.card {p : P // f p = y} :=
    Fintype.card_congr (AddMonoidHom.fiberEquivOfSurjective hf z y)
  have hcount : Fintype.card P =
      Fintype.card (ι → K) * Fintype.card {p : P // f p = y} := by
    calc
      Fintype.card P = Fintype.card (Σ z, {p : P // f p = z}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = ∑ z, Fintype.card {p : P // f p = z} := Fintype.card_sigma
      _ = ∑ _z : ι → K, Fintype.card {p : P // f p = y} :=
        Finset.sum_congr rfl fun z _ => hfib z
      _ = _ := by simp
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fun, P, f, boundedEval,
    LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk, funext_iff] using hcount

section Box

variable [Fintype σ]

/-- Box exponents, with each coordinate at most `d`. -/
abbrev Box (σ : Type*) (d : ℕ) := σ → Fin (d + 1)

/-- A box exponent as a finitely supported multi-index. -/
noncomputable def boxExponent (d : ℕ) (m : Box σ d) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (m j).val

@[simp] theorem boxExponent_apply (d : ℕ) (m : Box σ d) (j : σ) :
    boxExponent d m j = (m j).val := by
  classical
  simp [boxExponent]

theorem boxExponent_injective (d : ℕ) :
    Function.Injective (boxExponent (σ := σ) d) := by
  intro m n h
  funext j
  apply Fin.ext
  exact congrFun (congrArg Finsupp.toFun h) j

variable [DecidableEq σ]

/-- The full box-coefficient polynomial. -/
noncomputable def boxPolynomial (d : ℕ) (c : Box σ d → K) : MvPolynomial σ K :=
  ∑ m, monomial (boxExponent d m) (c m)

@[simp] theorem eval_boxPolynomial (d : ℕ) (c : Box σ d → K) (z : σ → K) :
    eval z (boxPolynomial d c) = ∑ m, c m * ∏ j, z j ^ (m j).val := by
  classical
  simp only [boxPolynomial, eval_sum, eval_monomial]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finsupp.prod_fintype]
  · simp
  · intro j
    simp

/-- Every polynomial of total degree at most `d` is a box polynomial. -/
theorem exists_boxPolynomial {d : ℕ} (p : MvPolynomial σ K) (hp : p.totalDegree ≤ d) :
    ∃ c : Box σ d → K, boxPolynomial d c = p := by
  classical
  refine ⟨fun m => coeff (boxExponent d m) p, ?_⟩
  ext u
  simp only [boxPolynomial, coeff_sum, coeff_monomial]
  by_cases hu : ∀ j, u j ≤ d
  · let m : Box σ d := fun j => ⟨u j, Nat.lt_succ_of_le (hu j)⟩
    have hm : boxExponent d m = u := by ext j; simp [m]
    have heq (n : Box σ d) : boxExponent d n = u ↔ n = m := by
      rw [← hm]
      exact (boxExponent_injective d).eq_iff
    simp only [heq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hm]
  · have hcoeff : coeff u p = 0 := by
      by_contra hc
      have hs : u ∈ p.support := mem_support_iff.mpr hc
      apply hu
      intro j
      exact (degreeOf_le_iff.mp (degreeOf_le_totalDegree p j) u hs).trans hp
    have hneq (m : Box σ d) : boxExponent d m ≠ u := by
      intro h
      apply hu
      intro j
      rw [← h, boxExponent_apply]
      exact Nat.le_of_lt_succ (m j).isLt
    simp [hneq, hcoeff]

/-- The full coefficient model really has box degree at most `d`. -/
theorem boxPolynomial_mem_restrictDegree (d : ℕ) (c : Box σ d → K) :
    boxPolynomial d c ∈ restrictDegree σ K d := by
  classical
  apply Submodule.sum_mem
  intro m _
  apply (monomial_mem_restrictSupport K).mpr
  left
  intro j
  exact Nat.le_of_lt_succ (m j).isLt

/-- Every individual endpoint variable has degree at most `d`. -/
theorem degreeOf_boxPolynomial_le (d : ℕ) (c : Box σ d → K) (j : σ) :
    (boxPolynomial d c).degreeOf j ≤ d := by
  classical
  apply degreeOf_le_iff.mpr
  intro m hm
  exact (mem_restrictDegree σ (boxPolynomial d c) d).mp
    (boxPolynomial_mem_restrictDegree d c) m hm j

/-- The coefficient-linear evaluation map on the full box of monomials. -/
noncomputable def boxEval (d : ℕ) (x : ι → σ → K) :
    (Box σ d → K) →ₗ[K] (ι → K) where
  toFun c i := ∑ m, c m * ∏ j, x i j ^ (m j).val
  map_add' c c' := by
    classical
    ext i
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' t c := by
    classical
    ext i
    simp [Finset.mul_sum, mul_assoc]

/-- Distinct edge-pair evaluations impose independent linear conditions, over
any field. No restriction on the field size is used. -/
theorem boxEval_surjective (x : ι → σ → K) (hx : Function.Injective x)
    {d : ℕ} (hd : Fintype.card ι - 1 ≤ d) :
    Function.Surjective (boxEval d x) := by
  intro y
  obtain ⟨p, hp, he⟩ := exists_interpolating_polynomial x hx y
  obtain ⟨c, hc⟩ := exists_boxPolynomial p (hp.trans hd)
  refine ⟨c, funext fun i => ?_⟩
  change (∑ m, c m * ∏ j, x i j ^ (m j).val) = y i
  rw [← eval_boxPolynomial, hc, he]

end Box

end Submission.Lower.Generic
