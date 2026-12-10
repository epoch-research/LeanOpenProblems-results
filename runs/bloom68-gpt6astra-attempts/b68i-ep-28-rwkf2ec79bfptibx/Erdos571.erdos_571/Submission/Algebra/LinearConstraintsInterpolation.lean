/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Box interpolation over arbitrary fields

The coordinate-separation proof of `point_indicator` is ported from the compiled
`LowerRouteAudit.point_indicator`. No assumption on the size or characteristic
of the field is needed. We use the harmless bound `card ι` rather than `card ι - 1`.
-/

noncomputable section

namespace Erdos571Proof.LinearConstraints

open Finset MvPolynomial Module

/-- Coordinatewise Lagrange interpolation needs no lower bound on the field size.
The degree bound `Fintype.card ι` is deliberately one larger than necessary and suffices for d = b*s. -/
theorem point_indicator {K : Type*} [Field K] {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → σ → K) (hx : Function.Injective x) (i : ι) :
    ∃ p : MvPolynomial σ K, p.totalDegree ≤ Fintype.card ι ∧
      ∀ j : ι, MvPolynomial.eval (x j) p = if j = i then 1 else 0 := by
  classical
  have sep : ∀ j : {j : ι // j ≠ i}, ∃ k : σ, x i k ≠ x j k := by
    intro j
    by_contra h
    have heq : x i = x j := by
      funext k
      simpa using not_not.mp (fun hk => h ⟨k, hk⟩)
    exact j.property (hx heq).symm
  choose coord hcoord using sep
  let fac (j : {j : ι // j ≠ i}) : MvPolynomial σ K :=
    C ((x i (coord j) - x j (coord j))⁻¹) * (X (coord j) - C (x j (coord j)))
  have hfdeg (j : {j : ι // j ≠ i}) : (fac j).totalDegree ≤ 1 := by
    calc
      (fac j).totalDegree ≤
          (C ((x i (coord j) - x j (coord j))⁻¹) : MvPolynomial σ K).totalDegree +
          (X (coord j) - C (x j (coord j)) : MvPolynomial σ K).totalDegree :=
        totalDegree_mul _ _
      _ ≤ 0 + max 1 0 := by
        simp only [totalDegree_C, zero_add]
        exact (totalDegree_sub _ _).trans (by simp)
      _ = 1 := by decide
  refine ⟨∏ j, fac j, ?_, ?_⟩
  · calc
      (∏ j, fac j).totalDegree ≤ ∑ j, (fac j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j : {j : ι // j ≠ i}, 1 := sum_le_sum fun j _ => hfdeg j
      _ = Fintype.card {j : ι // j ≠ i} := by simp
      _ ≤ Fintype.card ι := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · intro j
    by_cases hji : j = i
    · subst j
      rw [if_pos rfl, eval_prod]
      apply prod_eq_one
      intro z _
      simp only [fac, eval_mul, eval_C, eval_sub, eval_X]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr (hcoord z))
    · rw [if_neg hji, eval_prod]
      apply prod_eq_zero (mem_univ (⟨j, hji⟩ : {j : ι // j ≠ i}))
      simp [fac]

/-- Monomials with each individual exponent at most `d`. -/
abbrev Box (σ : Type*) (d : ℕ) := σ → Fin (d + 1)

variable {K σ ι : Type*} [Field K]

/-- Exponents in the box, in the finitely-supported representation used by `MvPolynomial`. -/
def boxExponent [Finite σ] {d : ℕ} (ν : Box σ d) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (ν i).val)

@[simp] theorem boxExponent_apply [Finite σ] {d : ℕ} (ν : Box σ d) (i : σ) :
    boxExponent ν i = (ν i).val := rfl

/-- The bounded-support index and the convenient product-of-`Fin` index agree. -/
def boxIndexEquiv [Finite σ] (d : ℕ) :
    {s : σ →₀ ℕ // ∀ i, s i ≤ d} ≃ Box σ d where
  toFun s i := ⟨s.val i, Nat.lt_succ_iff.mpr (s.property i)⟩
  invFun ν := ⟨boxExponent ν, fun i => Nat.lt_succ_iff.mp (ν i).isLt⟩
  left_inv s := by ext i; rfl
  right_inv ν := by ext i; rfl

/-- The monomial basis of the box polynomial space. -/
def boxBasis [Finite σ] (d : ℕ) :
    Basis (Box σ d) K (MvPolynomial.restrictDegree σ K d) :=
  (MvPolynomial.basisRestrictSupport K {s | ∀ i, s i ≤ d}).reindex (boxIndexEquiv d)

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem boxBasis_coe [Finite σ] (d : ℕ) (ν : Box σ d) :
    ((boxBasis (K := K) d ν : MvPolynomial.restrictDegree σ K d) : MvPolynomial σ K) =
      MvPolynomial.monomial (boxExponent ν) 1 := by
  change (((MvPolynomial.basisRestrictSupport K {s : σ →₀ ℕ | ∀ i, s i ≤ d}).reindex
    (boxIndexEquiv d)) ν).val = _
  rw [Basis.reindex_apply]
  change ((AddMonoidAlgebra.supportedEquivFinsupp _).symm (Finsupp.single _ 1)).val = _
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.supportedEquivFinsupp_symm_single (R := K) _ _ _

/-- Evaluation on the box polynomial subspace. -/
def boxEvaluation [Finite σ] (d : ℕ) (x : ι → σ → K) :
    (Box σ d → K) →ₗ[K] (ι → K) :=
  (LinearMap.pi fun j => (MvPolynomial.aeval (x j)).toLinearMap.comp
    (MvPolynomial.restrictDegree σ K d).subtype).comp (boxBasis d).equivFun.symm.toLinearMap

/-- The coefficient matrix for box evaluation. -/
def boxMatrix [Fintype σ] [DecidableEq σ] (d : ℕ) (x : ι → σ → K) : Matrix ι (Box σ d) K :=
  fun j ν => ∏ i, x j i ^ (ν i).val

/-- The abstract basis-coordinate map is exactly the usual monomial evaluation matrix. -/
theorem boxEvaluation_apply [Fintype σ] [DecidableEq σ] (d : ℕ) (x : ι → σ → K)
    (c : Box σ d → K) (j : ι) :
    boxEvaluation d x c j = ∑ ν, boxMatrix d x j ν * c ν := by
  classical
  simp only [boxEvaluation, LinearMap.comp_apply, LinearMap.pi_apply,
    LinearEquiv.coe_coe, Basis.equivFun_symm_apply, map_sum, map_smul,
    Submodule.subtype_apply, boxBasis_coe, AlgHom.toLinearMap_apply,
    MvPolynomial.aeval_eq_eval, MvPolynomial.eval_monomial, one_mul]
  simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), boxExponent_apply,
    smul_eq_mul, boxMatrix, mul_comm]

/-- Every value tuple at distinct points is attained by a box polynomial when
`d ≥ card ι`. This has no field-size or characteristic hypothesis. -/
theorem boxEvaluation_surjective [Fintype σ] [DecidableEq σ] [Fintype ι]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x) (hd : Fintype.card ι ≤ d) :
    Function.Surjective (boxEvaluation d x) := by
  classical
  choose p hp heval using point_indicator x hx
  have hpbox (i : ι) : p i ∈ MvPolynomial.restrictDegree σ K d := by
    apply MvPolynomial.restrictTotalDegree_le_restrictDegree σ K d
    exact (MvPolynomial.mem_restrictTotalDegree σ d _).mpr ((hp i).trans hd)
  intro y
  let q : MvPolynomial.restrictDegree σ K d := ∑ i, y i • ⟨p i, hpbox i⟩
  refine ⟨(boxBasis d).equivFun q, ?_⟩
  ext j
  simp only [boxEvaluation, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, q, map_sum, map_smul]
  simp [MvPolynomial.aeval_eq_eval, heval]

/-- Surjectivity expressed directly for the finite coefficient matrix. -/
theorem boxMatrix_surjective [Fintype σ] [DecidableEq σ] [Fintype ι]
    (d : ℕ) (x : ι → σ → K) (hx : Function.Injective x) (hd : Fintype.card ι ≤ d) :
    Function.Surjective (boxMatrix d x).mulVec := by
  have h : (boxMatrix d x).mulVec = boxEvaluation d x := by
    funext c j
    exact (boxEvaluation_apply d x c j).symm
  rw [h]
  exact boxEvaluation_surjective d x hx hd

/-- The polynomial with the indicated box-monomial coefficients. -/
def boxPolynomial [Fintype σ] [DecidableEq σ] (d : ℕ) (c : Box σ d → K) :
    MvPolynomial σ K := ∑ ν, MvPolynomial.monomial (boxExponent ν) (c ν)

/-- Evaluation of the explicit coefficient polynomial. -/
theorem boxPolynomial_eval [Fintype σ] [DecidableEq σ]
    (d : ℕ) (c : Box σ d → K) (x : σ → K) :
    MvPolynomial.eval x (boxPolynomial d c) = ∑ ν, (∏ i, x i ^ (ν i).val) * c ν := by
  classical
  simp only [boxPolynomial, eval_sum, eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), boxExponent_apply, mul_comm]

/-- When points lie in a smaller field, the coefficient equations have entries
in that field, even though the unknown coefficient values lie in an extension. -/
theorem boxPolynomial_eval_map {Ω : Type*} [Field Ω] [Algebra K Ω]
    [Fintype σ] [DecidableEq σ] (d : ℕ) (c : Box σ d → Ω) (x : σ → K) :
    MvPolynomial.eval (algebraMap K Ω ∘ x) (boxPolynomial d c) =
      ∑ ν, algebraMap K Ω (∏ i, x i ^ (ν i).val) * c ν := by
  rw [boxPolynomial_eval]
  simp only [map_prod, map_pow, Function.comp_apply]

@[simp] theorem card_box [Fintype σ] [DecidableEq σ] (d : ℕ) :
    Fintype.card (Box σ d) = (d + 1) ^ Fintype.card σ := by
  simp [Box]

end Erdos571Proof.LinearConstraints
