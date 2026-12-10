import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.ZMod

/-!
# Counting coefficients subject to evaluation constraints

All transcendence degrees are those of the indicated generated fields, not of the
ambient host field. No independence of the coefficients is needed for the upper bound.
The generic case uses `trdeg_over_generic_le` to pass from the joint bound to a bound
over the coefficient field. With `[CharP K 2]`, `letI := ZMod.algebra K 2` supplies
the base-field structure for `petal_trdeg_le`.
-/

set_option autoImplicit false

namespace Erdos571.Dimension

open Function Set Module Submodule IntermediateField
open scoped BigOperators

noncomputable section

section Count

variable {K : Type*} [Field K]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- Adjoining a finite array of field elements costs at most its length in trdeg. -/
theorem trdeg_adjoin_range_le (F : Type*) [Field F] [Algebra F K]
    {I : Type*} [Fintype I] (x : I → K) :
    Algebra.trdeg F (IntermediateField.adjoin F (range x)) ≤ (Fintype.card I : Cardinal) := by
  -- The field adjoin is the fraction field of the algebra adjoin, so adds no trdeg.
  rw [← trdeg_add_eq F (Algebra.adjoin F (range x)),
    trdeg_eq_zero (R := Algebra.adjoin F (range x)), add_zero, Algebra.adjoin_range_eq_range_aeval]
  let f := MvPolynomial.aeval (R := F) x
  have h := lift_trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective
  simpa [f, Cardinal.mk_fintype] using h

/-- For each of `I` coefficient vectors, impose the same independent rows over `F`,
with right hand sides in `F`. Only the complementary directions can cost trdeg. -/
theorem trdeg_coeff_le (F : Type*) [Field F] [Algebra F K]
    {I J T : Type*} [Fintype I] [Fintype J] [Fintype T]
    (c : I → J → K) (row : T → J → F) (ind : LinearIndependent F row)
    (rhs : I → T → F) (eqs : ∀ i t, ∑ j, row t j • c i j = algebraMap F K (rhs i t)) :
    Algebra.trdeg F (adjoin F (range (uncurry c))) ≤
      ↑(Fintype.card I * (Fintype.card J - Fintype.card T)) := by
  classical
  let U := span F (range row)
  obtain ⟨W, hW⟩ := U.exists_isCompl
  have dimW : finrank F W = Fintype.card J - Fintype.card T := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    rw [show finrank F U = _ from finrank_span_eq_card ind, finrank_pi] at h
    omega
  let B := Module.finBasis F W
  let form (i : I) : (J → F) →ₗ[F] K := ∑ j, (LinearMap.proj j).smulRight (c i j)
  have form_apply (i : I) (x : J → F) : form i x = ∑ j, x j • c i j := by
    simp [form, LinearMap.sum_apply]
  let g (p : I × Fin (finrank F W)) : K := form p.1 (B p.2)
  let L := adjoin F (range g)
  have hform (i : I) (x : J → F) : form i x ∈ L := by
    let P := L.toSubalgebra.toSubmodule.comap (form i)
    suffices h : U ⊔ W ≤ P from h (hW.sup_eq_top.symm ▸ Submodule.mem_top)
    refine sup_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨t, rfl⟩
      change form i (row t) ∈ L
      rw [form_apply, eqs]
      exact L.algebraMap_mem _
    · intro w hw
      let w' : W := ⟨w, hw⟩
      change W.subtype w' ∈ P
      rw [← B.sum_repr w', map_sum]
      refine P.sum_mem fun t _ => ?_
      rw [map_smul]
      exact P.smul_mem _ (show form i (B t) ∈ L from subset_adjoin F _ ⟨(i, t), rfl⟩)
  have hle : adjoin F (range (uncurry c)) ≤ L := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    simpa [form_apply, Pi.single_apply, ite_smul] using hform i (Pi.single j 1)
  let incl := IntermediateField.inclusion hle
  exact (trdeg_le_of_injective incl incl.injective).trans <| by
    simpa [Fintype.card_prod, dimW] using trdeg_adjoin_range_le F g

/-- Over the original base field, adjoin the vertex coordinates first, then the
constrained coefficients. The coordinate array need not be algebraically independent. -/
theorem trdeg_joint_le (k : Type*) [Field k] [Algebra k K]
    {C I J T : Type*} [Fintype C] [Fintype I] [Fintype J] [Fintype T]
    (coord : C → K) (c : I → J → K)
    (row : T → J → adjoin k (range coord))
    (ind : LinearIndependent (adjoin k (range coord)) row)
    (rhs : I → T → adjoin k (range coord))
    (eqs : ∀ i t, ∑ j, row t j • c i j = (rhs i t : K)) :
    Algebra.trdeg k (adjoin k (range coord ∪ range (uncurry c))) ≤
      ↑(Fintype.card C + Fintype.card I * (Fintype.card J - Fintype.card T)) := by
  let F := adjoin k (range coord)
  rw [← adjoin_adjoin_left, Nat.cast_add]
  change Algebra.trdeg k (adjoin F (range (uncurry c))) ≤ _
  rw [← trdeg_add_eq k F]
  exact add_le_add (trdeg_adjoin_range_le k coord) (trdeg_coeff_le F c row ind rhs eqs)

/-- If the coefficients really are indeterminates, their entire count can be canceled.
In particular a joint bound `D + b*r` gives a coordinate bound `b*r` over `k(c)`. -/
theorem trdeg_over_generic_le (k : Type*) [Field k] [Algebra k K]
    {I : Type*} [Fintype I] (c : I → K) (hc : AlgebraicIndependent k c) (X : Set K) {n : ℕ}
    (joint : Algebra.trdeg k (adjoin k (X ∪ range c)) ≤ ↑(Fintype.card I + n)) :
    Algebra.trdeg (adjoin k (range c)) (adjoin (adjoin k (range c)) X) ≤ (n : Cardinal) := by
  let A := adjoin k (range c)
  let z (i : I) : A := ⟨c i, subset_adjoin _ _ (mem_range_self i)⟩
  have hz : AlgebraicIndependent k z := .of_comp A.val hc
  have hA : (Fintype.card I : Cardinal) ≤ Algebra.trdeg k A := by
    simpa [Cardinal.mk_fintype] using hz.lift_cardinalMk_le_trdeg
  rw [Set.union_comm, ← adjoin_adjoin_left, Nat.cast_add] at joint
  change Algebra.trdeg k (adjoin A X) ≤ _ at joint
  rw [← trdeg_add_eq k A] at joint
  have h := (add_le_add_left hA (Algebra.trdeg A (adjoin A X))).trans joint
  rwa [add_comm (Fintype.card I : Cardinal) _, add_comm (Fintype.card I : Cardinal) _,
    Cardinal.add_nat_le_add_nat_iff] at h

end Count

section Interpolation

open MvPolynomial

/-- Index of a coefficient in the full polynomial space of total degree at most `d`. -/
abbrev Powers (σ : Type*) (d : ℕ) := {n : σ →₀ ℕ // n.degree ≤ d}

instance powersFintype (σ : Type*) [Finite σ] (d : ℕ) : Fintype (Powers σ d) :=
  (Finsupp.finite_of_degree_le (σ := σ) d).fintype

/-- Row of monomial evaluations at `x`. -/
def evalRow {F σ : Type*} [Field F] (d : ℕ) (x : σ → F) (n : Powers σ d) : F :=
  n.val.prod fun j k => x j ^ k

/-- An indicator of a single node among distinct multivariate nodes. Each other node
costs just one affine factor; the separating coordinate may depend on that node. -/
theorem exists_separator {F σ T : Type*} [Field F] [Fintype T]
    (x : T → σ → F) (inj : Injective x) (t : T) :
    ∃ p : MvPolynomial σ F, p.totalDegree ≤ Fintype.card T - 1 ∧
      eval (x t) p = 1 ∧ ∀ j, j ≠ t → eval (x j) p = 0 := by
  classical
  have sep (j : T) (hj : j ≠ t) : ∃ k, x t k ≠ x j k := by
    by_contra! h
    exact hj (inj (funext h)).symm
  let q (j : T) : MvPolynomial σ F := if hj : j = t then 1 else
    let k := (sep j hj).choose
    C ((x t k - x j k)⁻¹) * (X k - C (x j k))
  have deg (j : T) : (q j).totalDegree ≤ 1 := by
    dsimp only [q]
    split
    · simp
    · rename_i hj
      let k := (sep j hj).choose
      exact (totalDegree_mul _ _).trans <| by simpa using totalDegree_sub_C_le (X k) (x j k)
  have hit (j : T) : eval (x t) (q j) = 1 := by
    by_cases hj : j = t
    · simp [q, hj]
    · simp [q, hj, sub_ne_zero.mpr (sep j hj).choose_spec]
  have miss (j : T) (hj : j ≠ t) : eval (x j) (q j) = 0 := by simp [q, hj]
  let s := Finset.univ.erase t
  refine ⟨∏ j ∈ s, q j, (totalDegree_finsetProd s q).trans ?_, ?_, ?_⟩
  · exact (Finset.sum_le_sum fun j (_ : j ∈ s) => deg j).trans <| by simp [s]
  · simp [map_prod, hit]
  · intro j hj
    rw [map_prod]
    exact Finset.prod_eq_zero (by simpa [s] using hj : j ∈ s) (miss j hj)

/-- Multivariate interpolation of arbitrary values without any cardinality hypothesis on `F`. -/
theorem exists_interpolant {F σ T : Type*} [Field F] [Fintype T]
    (x : T → σ → F) (inj : Injective x) (y : T → F) :
    ∃ p : MvPolynomial σ F, p.totalDegree ≤ Fintype.card T - 1 ∧ ∀ t, eval (x t) p = y t := by
  classical
  choose q deg hit miss using exists_separator x inj
  refine ⟨∑ t, C (y t) * q t, totalDegree_finsetSum_le (fun t _ =>
    (totalDegree_mul _ _).trans (by simpa using deg t)), fun t => ?_⟩
  rw [map_sum, Finset.sum_eq_single t]
  · simp [hit]
  · intro j _ hj
    simp [miss j t hj.symm]
  · simp

/-- Full row rank for all degree-`≤ d` monomials whenever `d ≥ #T - 1`.
This works over finite fields too; no projection onto a single coordinate is assumed. -/
theorem linearIndependent_evalRow {F σ T : Type*} [Field F] [Fintype T]
    {d : ℕ} (x : T → σ → F) (inj : Injective x) (hd : Fintype.card T - 1 ≤ d) :
    LinearIndependent F (fun t => evalRow d (x t)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun a ha t => ?_
  let L : MvPolynomial σ F →ₗ[F] F := ∑ j, a j • (aeval (x j)).toLinearMap
  have hker : restrictTotalDegree σ F d ≤ L.ker := by
    rw [restrictTotalDegree, restrictSupport_eq_span, Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    have h := congrFun ha (⟨n, hn⟩ : Powers σ d)
    simpa [LinearMap.mem_ker, L, LinearMap.sum_apply, Finset.sum_apply,
      aeval_monomial, evalRow] using h
  obtain ⟨p, hp, evalp⟩ := exists_interpolant x inj (fun j => if j = t then 1 else 0)
  have h := hker ((mem_restrictTotalDegree σ d p).mpr (hp.trans hd))
  simpa [LinearMap.mem_ker, L, LinearMap.sum_apply, aeval_eq_eval, evalp, mul_ite] using h

/-- Actual polynomial with the specified coefficient array. -/
def polyOfCoeffs {K σ : Type*} [Field K] [Finite σ] {d : ℕ}
    (c : Powers σ d → K) : MvPolynomial σ K := ∑ n, monomial n.val (c n)

@[simp] theorem coeff_polyOfCoeffs {K σ : Type*} [Field K] [Finite σ] {d : ℕ}
    (c : Powers σ d → K) (n : Powers σ d) : coeff n.val (polyOfCoeffs c) = c n := by
  classical
  simp [polyOfCoeffs, coeff_sum, coeff_monomial, Subtype.coe_inj]

theorem totalDegree_polyOfCoeffs {K σ : Type*} [Field K] [Finite σ] {d : ℕ}
    (c : Powers σ d → K) : (polyOfCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun n _ => (totalDegree_monomial_le n.val (c n)).trans n.property

theorem eval_polyOfCoeffs {K σ : Type*} [Field K] [Finite σ] {d : ℕ}
    (x : σ → K) (c : Powers σ d → K) :
    eval x (polyOfCoeffs c) = ∑ n, evalRow d x n * c n := by
  simp [polyOfCoeffs, map_sum, eval_monomial, evalRow, mul_comm]

end Interpolation

section Evaluations

open MvPolynomial

variable {K : Type*} [Field K]

/-- `#I * #(Powers σ d)` is the total number `D` of coefficients (in all polynomials).
Evaluations at the `#T` distinct points save `#I * #T` in the joint trdeg.
All inputs and target values must belong to the field of the counted coordinates. -/
theorem trdeg_evaluation_le (k : Type*) [Field k] [Algebra k K]
    {C I σ T : Type*} [Fintype C] [Fintype I] [Finite σ] [Fintype T] {d : ℕ}
    (coord : C → K) (c : I → Powers σ d → K) (x : T → σ → K) (y : I → T → K)
    (hx : ∀ t j, x t j ∈ adjoin k (range coord)) (hy : ∀ i t, y i t ∈ adjoin k (range coord))
    (inj : Injective x) (hd : Fintype.card T - 1 ≤ d)
    (heval : ∀ i t, eval (x t) (polyOfCoeffs (c i)) = y i t) :
    Algebra.trdeg k (adjoin k (range coord ∪ range (uncurry c))) ≤
      ↑(Fintype.card I * Fintype.card (Powers σ d) + Fintype.card C -
        Fintype.card I * Fintype.card T) := by
  let F := adjoin k (range coord)
  let z (t : T) (j : σ) : F := ⟨x t j, hx t j⟩
  let v (i : I) (t : T) : F := ⟨y i t, hy i t⟩
  have hz : Injective z := fun t u h => inj (funext fun j => congrArg Subtype.val (congrFun h j))
  have ind := linearIndependent_evalRow z hz hd
  have eqs (i : I) (t : T) : ∑ n, evalRow d (z t) n • c i n = (v i t : K) := by
    change _ = y i t
    rw [← heval, eval_polyOfCoeffs]
    apply Finset.sum_congr rfl
    intro n _
    simp [IntermediateField.smul_def, evalRow, Finsupp.prod, SubmonoidClass.coe_finsetProd, z]
  have h := trdeg_joint_le k coord c _ ind v eqs
  have hm : Fintype.card T ≤ Fintype.card (Powers σ d) := by
    simpa using ind.fintype_card_le_finrank
  rwa [Nat.mul_sub, ← Nat.add_sub_assoc (Nat.mul_le_mul_left _ hm),
    Nat.add_comm (Fintype.card C)] at h

/-- On actual edges the hidden output is a function of the input. Hence two distinct
full edges cannot share the same input (even if some visible coordinates coincide). -/
theorem injective_inputs_of_edges {T X H : Type*} (x : T → X) (y : T → H)
    (f : X → H) (edge : ∀ t, f (x t) = y t) (distinct : Injective fun t => (x t, y t)) :
    Injective x := by
  intro t u h
  exact distinct (Prod.ext h <| (edge t).symm.trans ((congrArg f h).trans (edge u)))

/-- Petal count over `𝔽₂`: `a = u`, `b = e`, `m = s*b`.  The flat coordinate
array is indexed by a slot and a vertex (a root, or an unroot in one of the petals).
`x` packs `(U,Vvis)`; `y` is `Vhid`. Distinctness is only required of *full edges*.
The count holds for every `s`, in particular for `s = b*r+1`. -/
theorem petal_trdeg_le [Algebra (ZMod 2) K] {a b r s d : ℕ}
    (coord : Fin b × (Fin r ⊕ Fin s × Fin a) → K)
    (c : Fin a → Powers (Fin b ⊕ Fin (b - a)) d → K)
    (x : (Fin s × Fin b) → (Fin b ⊕ Fin (b - a)) → K) (y : (Fin s × Fin b) → Fin a → K)
    (hx : ∀ t j, x t j ∈ range coord) (hy : ∀ t i, y t i ∈ range coord)
    (distinct : Injective fun t => (x t, y t)) (hd : s * b - 1 ≤ d)
    (edge : ∀ t i, eval (x t) (polyOfCoeffs (c i)) = y t i) :
    Algebra.trdeg (ZMod 2) (adjoin (ZMod 2) (range coord ∪ range (uncurry c))) ≤
      ↑(a * Fintype.card (Powers (Fin b ⊕ Fin (b - a)) d) + b * r) := by
  have inj := injective_inputs_of_edges x y (fun w i => eval w (polyOfCoeffs (c i)))
    (fun t => funext (edge t)) distinct
  have h := trdeg_evaluation_le (ZMod 2) coord c x (fun i t => y t i)
    (fun t j => subset_adjoin _ _ (hx t j)) (fun i t => subset_adjoin _ _ (hy t i))
    inj (by simpa using hd) (fun i t => edge t i)
  have cancel (D : ℕ) : D + b * (r + s * a) - a * (s * b) = D + b * r := by
    rw [Nat.mul_add, ← Nat.add_assoc, show b * (s * a) = a * (s * b) by ac_rfl,
      Nat.add_sub_cancel]
  simpa only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, cancel] using h

end Evaluations
end
end Erdos571.Dimension

-- Standalone kernel dependency checks for the count, interpolation, and specialization.
