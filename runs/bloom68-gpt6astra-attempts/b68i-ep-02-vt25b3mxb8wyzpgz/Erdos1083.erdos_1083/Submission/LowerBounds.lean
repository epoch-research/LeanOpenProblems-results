/-
Copyright (c) 2026 Antoine du Fresne von Hohenesche. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine du Fresne von Hohenesche

Finite-input adaptation for Erdős 1083, based on
LeanPool/BannaiBannaiStanton/BoundOnDistanceSet.lean.
-/

import Submission.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# An unconditional BBS lower bound for Erdős 1083

Only the part of the Bannai–Bannai–Stanton proof needed for finite point sets
is retained. In particular, neither the infinite-set finiteness argument nor
the general matrix-rank/negative-inertia bounds are needed here.

This gives exponent `1 / d`, not the unresolved exponent `2 / d`.
-/

set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped BigOperators EuclideanGeometry

namespace Erdos1083.BBS

attribute [local instance] Classical.propDecidable

/-- The set of distances realized between distinct points of a set `S`. -/
def distanceSet {M : Type*} [MetricSpace M] (S : Set M) : Set ℝ :=
  { r : ℝ | ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = dist x y }

section Polynomials

variable {R : Type*} [CommRing R]

-- Some useful definitions of polynomials.
-- We define the squared distance polynomial
-- in 2d variables (representing two points in ℝ^d):
/-- The squared-distance polynomial used to encode pairwise distances of a distance set. -/
noncomputable def distPoly (d : ℕ) :
  MvPolynomial (Fin (2 * d)) R :=
  ∑ i : Fin d,
    (X (Fin.castLE (by linarith) i) - X ⟨d + i, by omega⟩)^2

-- For a fixed point y ∈ R^d, we define the squared distance polynomial in d variables
-- representing the squared distance from y:
/-- The squared-distance polynomial expressed from a fixed reference point. -/
noncomputable def distPolyFrom {d : ℕ}
 (y : EuclideanSpace R (Fin d)) : MvPolynomial (Fin d) R :=
  ∑ i : Fin d, (X i - C (y i))^2

-- The product of the polynomials (r^2 - distPoly) for all r in a finite set D.
/-- The product over a finite distance set of the shifted squared-distance polynomials. -/
noncomputable def productDistPoly (d : ℕ) (D : Finset R) :
    MvPolynomial (Fin (2 * d)) R :=
  ∏ r ∈ D, (C (r^2) - distPoly d)

-- The product of the polynomials (r^2 - distPolyFrom y) for all r in a finite set D.
/-- The product form of `productDistPoly` taken from a fixed reference point. -/
noncomputable def productDistPolyFrom {d : ℕ}
  (y : EuclideanSpace R (Fin d)) (D : Finset R) : MvPolynomial (Fin d) R :=
  ∏ r ∈ D, (C (r^2) - distPolyFrom y)

-- Bound on the total degree of distPoly.
lemma degree_distPoly (d : ℕ) :
    (distPoly d : MvPolynomial (Fin (2 * d)) R).totalDegree ≤ 2 := by
  by_cases R_nontrivial : Nontrivial R
  · apply (totalDegree_finsetSum _ _).trans
    simp only [sub_eq_add_neg, Finset.sup_le_iff, Finset.mem_univ, forall_const]
    intro i
    apply (totalDegree_pow _ _).trans
    rw [mul_le_iff_le_one_right Nat.zero_lt_two]
    apply (totalDegree_add _ _).trans
    simp [totalDegree_X, totalDegree_neg]
  · rw [not_nontrivial_iff_subsingleton] at R_nontrivial
    simp [Subsingleton.elim (distPoly d)  0]

-- Bound on the total degree of productDistPoly.
lemma degree_productDistPoly_le
    {d : ℕ}
    (D : Finset R) : (productDistPoly d D).totalDegree ≤ 2 * D.card := by
  apply (totalDegree_finsetProd _ _).trans
  have : ∑ r ∈ D, 2 =  2 * D.card:= by simp [mul_comm]
  -- each degree is ≤ 2 by previous lemma
  rw [← this]
  apply Finset.sum_le_sum
  intro i hi
  apply (totalDegree_sub _ _).trans
  simpa only [totalDegree_neg, totalDegree_C, zero_le, sup_of_le_right] using degree_distPoly d

-- Connecting distPoly and distPolyFrom via evaluation. More precisely,
-- evaluating distPoly at the point (x,y) ∈ R^{2d} is equivalent to
-- evaluating distPolyFrom y at the point x ∈ R^d.
lemma eval_distPoly_eq_eval_distPolyFrom {d : ℕ}
    (x y : EuclideanSpace R (Fin d)) :
    eval ((Fin.append x y) ∘ Fin.cast (by rw [two_mul])) (distPoly d) =
    eval x (distPolyFrom y) := by
  simp only [distPoly, map_sum, map_pow, map_sub, eval_X, Function.comp_apply, Fin.cast_castLE,
    Fin.append_left', Fin.cast_mk, distPolyFrom, eval_C]
  congr with i
  congr
  change Fin.append x.ofLp y.ofLp (Fin.natAdd d i) = y.ofLp i
  rw [Fin.append_right]

-- In ℝ, evaluating the polynomial productDistPolyFrom y at a point x
-- yields 0 (provided dist(x,y) ∈ D).
lemma eval_productDistPolyFrom_ne {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
 (D : Finset ℝ) (h_dist : dist x y ∈ D) :
    -- For Real Euclidean Space specifically:
    eval x (productDistPolyFrom y D) = 0 := by
  unfold productDistPolyFrom distPolyFrom
  simp only [map_prod, map_sub, map_pow, eval_C, map_sum, eval_X, Finset.prod_eq_zero_iff]
  use dist x y, h_dist
  rw [PiLp.dist_sq_eq_of_L2, sub_eq_zero]
  congr with i
  rw [sq_eq_sq_iff_abs_eq_abs, abs_dist]; rfl

end Polynomials

section Dimension


variable {F : Type*} [Field F]

-- Definition of the dimension of the space of polynomial functions of
-- degree ≤ s on a set A ⊆ F^d. This is defined as the dimension of
-- the range of the evaluation map from the submodule of
-- multivariate polynomials of restricted degree ≤ s to the space of functions A → F.
-- We first define this evaluation map.
/-- Evaluation of restricted polynomials as a linear map on bounded-degree monomials. -/
noncomputable def evalMapRestricted {d : ℕ}
  (A : Finset (EuclideanSpace F (Fin d))) (s : ℕ) :
    restrictTotalDegree (Fin d) F s →ₗ[F] (A → F) := {
  toFun := fun p a => eval (a : Fin d → F) p.1
  map_add' := by intros; ext; simp only [Submodule.coe_add, map_add, Pi.add_apply]
  map_smul' := by intros; ext; simp only [SetLike.val_smul, smul_eval, RingHom.id_apply,
    Pi.smul_apply, smul_eq_mul]}

-- Now we define dim A s as the finite rank (dimension) of the range of evalMapRestricted A s.
/-- The dimension of the space of polynomials of bounded total degree used in the rank bound. -/
noncomputable def dim {d : ℕ}
    (A : Finset (EuclideanSpace F (Fin d))) (s : ℕ) : ℕ :=
  Module.finrank F (LinearMap.range (evalMapRestricted A s))

-- By the rank-nullity theorem, we can bound dim A s by
-- the number of monomials in F[X_0,...,X_{d-1}] of degree ≤ s,
-- which is given by (d + s) choose s = (s + d) choose d (a classic stars & bars
-- combinatorial argument). While this counting argument is standard,
-- its formalization in Mathlib requires some work. We utilise the lemma
-- `Sym.card_sym_eq_choose`, which counts the elements in the d-th symmetric
-- power of a type α (representing d-tuples up to permutation).
-- This is relevant because monomials of degree ≤ s in d variables are
-- in bijection with multisets over Fin d of cardinality ≤ s.
-- We establish equivalences to count the number of such monomials.
-- This section involves significant technical details. We first define an equivalence
-- between monomials of degree ≤ s and multisets over Fin d of cardinality ≤ s.
open Multiset

/-- Sends a bounded-degree monomial exponent vector to its multiset of variables. -/
noncomputable def finsuppToMultisetRestricted {d s : ℕ} :
  {f : Fin d →₀ ℕ | f.sum (fun _ n ↦ n) ≤ s} ≃ {m : Multiset (Fin d) // Multiset.card m ≤ s} :=
  Equiv.subtypeEquiv Multiset.toFinsupp.symm.toEquiv (by
    intro f
    simp [AddEquiv.toEquiv_eq_coe, Multiset.toFinsupp_symm_apply]
    rfl)

-- Next, we define an equivalence between multisets of cardinality ≤ s
-- and the symmetric power of Option (Fin d) of order s. We use the
-- fact that the cardinality of the filterMap of a multiset over Option α
-- equals the count of elements 'a' in the multiset such that (f a).isSome.
-- Introducing Option allows us to "pad" multisets of cardinality ≤ s
-- to multisets of cardinality s by adding 'none' elements (representing
-- the slack variable in the combinatorial argument).
-- First, we prove a general lemma about filterMap and countP.
lemma card_filterMap_eq_countP {α β : Type*} (f : α → Option β) (s : Multiset α) :
  Multiset.card (s.filterMap f) = Multiset.countP (fun a => (f a).isSome) s := by
  induction s using Multiset.induction_on with
  | empty => simp only [filterMap_zero, card_zero, countP_zero]
  | cons a s ih =>
    rw [filterMap_cons, countP_cons]
    cases h : f a
    · simp only [Option.map_none, Option.getD_none, zero_add, ih, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, add_zero]
    · simp only [Option.map_some, Option.getD_some, singleton_add, card_cons, ih,
      Option.isSome_some, ↓reduceIte]

-- We also need a decomposition lemma for multisets over Option α,
-- separating them into multisets over α and the count of 'none' elements.
-- This facilitates the equivalence definition by isolating the 'some' elements
-- from the 'none' elements.

lemma multiset_decomposition_option {α : Type*} [DecidableEq α] (m : Multiset (Option α)) :
  m = (m.filterMap id).map Option.some + replicate (m.count Option.none) Option.none := by
  induction m using Multiset.induction_on with
  | empty => simp only [filterMap_zero, map_zero, notMem_zero, not_false_eq_true,
    count_eq_zero_of_notMem, replicate_zero, add_zero]
  | cons a s ih =>
    induction a with
    | none => simp only [← ih, filterMap_cons_none, id_eq, count_cons_self, replicate_succ,add_cons]
    | some val => simpa only [id_eq, Option.some.injEq, filterMap_cons_some, map_cons, ne_eq,
      reduceCtorEq, not_false_eq_true, count_cons_of_ne, cons_add, cons_inj_right]

-- We now define the equivalence between multisets of cardinality ≤ s
-- and the symmetric power of Option (Fin d) of order s. This final equivalence
-- allows us to count the monomials of degree ≤ s. Essentially, multisets of
-- cardinality ≤ s over Fin d are in bijection with multisets of cardinality s
-- over Option (Fin d) via padding with 'none' elements.
/-- Encodes a degree-`s` multiset over `Fin d` in a symmetric power of `Option (Fin d)`. -/
def multisetToSymOption {d s : ℕ} :
  {m : Multiset (Fin d) // card m ≤ s} ≃ Sym (Option (Fin d)) s :=
  { toFun := fun ⟨m, hm⟩ => ⟨m.map Option.some + replicate (s - m.card) Option.none, by
      simpa only [card_add, card_map, card_replicate] using Nat.add_sub_of_le hm⟩
    invFun := fun ⟨m', hm'⟩ => ⟨m'.filterMap id, by
      rw [← hm', card_filterMap_eq_countP]
      exact countP_le_card _ _⟩
    left_inv := fun ⟨m, hm⟩ => by
      simp only [filterMap_add, filterMap_map, CompTriple.comp_eq,  Subtype.mk.injEq]
      have h1 : filterMap some m = m := by
        induction m using Multiset.induction_on <;> simp
      erw [h1]
      simp only [add_eq_left, eq_zero_iff_forall_notMem, mem_filterMap, mem_replicate, ne_eq, id_eq,
        exists_eq_right, reduceCtorEq, and_false, not_false_eq_true, implies_true]
    right_inv := fun ⟨m', hm'⟩ => by
      apply Subtype.ext
      subst hm'
      dsimp
      conv_rhs => rw [multiset_decomposition_option m']
      congr 2
      have : m'.card = m'.countP (fun x => x.isSome) + m'.countP (fun x => x.isNone) := by
        rw [card_eq_countP_add_countP (fun x => x.isSome)]
        congr; ext x; simp [Option.isNone]
      simp only [this, countP_eq_card_filter, Option.isNone_iff_eq_none, card_filterMap_eq_countP,
        id_eq, add_tsub_cancel_left, count_eq_card_filter_eq]
      congr with x; rw [eq_comm] }

-- We can now instantiate the Fintype structure on the set of monomials of degree ≤ s.
noncomputable instance fintypeMonomialsBoundedDegree {d s : ℕ} :
    Fintype {f : Fin d →₀ ℕ | f.sum (fun _ n ↦ n) ≤ s} :=
  Fintype.ofEquiv (Sym (Option (Fin d)) s)
  (finsuppToMultisetRestricted.trans multisetToSymOption).symm

-- We compute the finrank of restrictTotalDegree (Fin d) F s,
-- which corresponds to the number of monomials of degree ≤ s in d variables,
-- using the derived equivalences and the lemma `Sym.card_sym_eq_choose`.
lemma restrictTotalDegree_finrank {d : ℕ} (s : ℕ) :
    Module.finrank F (restrictTotalDegree (Fin d) F s) = Nat.choose (d + s) s := by
    -- We know the dimension is the number of monomials of degree ≤ s.
    have h_rank_eq_card : Module.finrank F (restrictTotalDegree (Fin d) F s)
    = Fintype.card {f : Fin d →₀ ℕ | f.sum (fun _ n ↦ n) ≤ s} := by
      let b := basisMonomials (Fin d) F
      let S := {f : Fin d →₀ ℕ | f.sum (fun _ n ↦ n) ≤ s}
      -- We need tos show restrictTotalDegree is the span of monomials in S.
      rw [restrictTotalDegree, restrictSupport_eq_span]
      -- We need to show b '' S is linearly independent.
      have h_li : LinearIndependent F (b ∘ (Subtype.val : S → (Fin d →₀ ℕ))) :=
        b.linearIndependent.comp Subtype.val Subtype.coe_injective
      erw [Set.image_eq_range, finrank_span_eq_card h_li]
    rw [h_rank_eq_card, Fintype.card_congr (finsuppToMultisetRestricted.trans multisetToSymOption),
      Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin, Nat.succ_add_sub_one]

-- Finally, we prove the bound dim A s ≤ (d + s) choose s
-- using the rank-nullity theorem and the previous lemma.
lemma dim_le_min_card_and_binom
    {d : ℕ}
    (A : Finset (EuclideanSpace F (Fin d)))
    (s : ℕ) :
    dim A s ≤ (Nat.choose (d + s) s) := by
  rw [dim]
  -- Apply Rank-Nullity Inequality.
  have := LinearMap.finrank_range_add_finrank_ker (evalMapRestricted A s)
  rw [restrictTotalDegree_finrank s] at this
  exact Nat.le.intro this

end Dimension

section CrootLevPach

variable {F : Type*} [Field F]

lemma orthogonal_complement_dimension
    {d : ℕ}
    [DecidableEq (EuclideanSpace F (Fin d))]
    (A : Finset (EuclideanSpace F (Fin d)))
    (s : ℕ) :
    let Ω_F_A_s := LinearMap.range (evalMapRestricted A s)
    let B := Matrix.toBilin (Pi.basisFun F A) (1 : Matrix A A F)
    A.card = Module.finrank F ((Ω_F_A_s.dualAnnihilator).comap B) + dim A s := by
  -- We first introduce notations.
  intro Ω_F_A_s B
  -- We show that the bilinear form B is an isomorphism.
  have hB_inj : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    ext a
    have : B v (Pi.basisFun F A a) = 0 := by rw [hv]; simp
    rw [Matrix.toBilin_apply] at this
    simp only [Matrix.one_apply, Pi.basisFun_apply] at this
    rw [Finset.sum_eq_single a] at this
    · simp at this; assumption
    · intros b _ hba; simp [hba]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  have hB_surj : Function.Surjective B := by
    have h_dim : Module.finrank F (A → F) = Module.finrank F (Module.Dual F (A → F)) := by
      simp_all only [Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Subspace.dual_finrank_eq, B]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_dim).mp hB_inj
  let B_iso := LinearEquiv.ofBijective B ⟨hB_inj, hB_surj⟩
  -- Now we can compute the dimension.
  simp only [dim]
  -- We have an isomorphism between Ω_F_A_s_orth and
  -- the dual annihilator of Ω_F_A_s.
  have h_iso : Module.finrank F ((Ω_F_A_s.dualAnnihilator).comap B) =
               Module.finrank F Ω_F_A_s.dualAnnihilator := by
    have : (Ω_F_A_s.dualAnnihilator).comap B =
           (Ω_F_A_s.dualAnnihilator).map (B_iso.symm : Module.Dual F (A → F) →ₗ[F] (A → F)) := by
      ext x
      simp only [Submodule.mem_comap, Submodule.mem_map]
      constructor
      · intro h
        use B x
        constructor
        · exact h
        · change (B_iso.symm) (B_iso x) = x
          rw [LinearEquiv.symm_apply_apply]
      · rintro ⟨y, hy, rfl⟩
        change B_iso (B_iso.symm y) ∈ _
        rw [LinearEquiv.apply_symm_apply]
        exact hy
    rw [this]
    exact LinearEquiv.finrank_map_eq B_iso.symm Ω_F_A_s.dualAnnihilator
  -- We use a very classical result on dual annihilators.
  have h_ann : Module.finrank F Ω_F_A_s + Module.finrank F Ω_F_A_s.dualAnnihilator =
               Module.finrank F (A → F) := Subspace.finrank_add_finrank_dualAnnihilator_eq _
  have h_card : Module.finrank F (A → F) = A.card := by
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  linarith

/-
The second preliminary lemma:
Retaining the previous notation, we define for a monomial m (with coefficient 1)
where m : Fin (2 * d) →₀ ℕ, two polynomials m_left : Fin d →₀ ℕ and m_right : Fin d →₀ ℕ.
These are defined by m_left i = m i and m_right i = m (d + i) for i ∈ Fin d.
Then, for all a, b ∈ F^d, we have:
eval ((Fin.append a b) ∘ Fin.cast (by rw [two_mul])) (monomial m 1)
= eval a (monomial (m_left m) 1) * eval b (monomial (m_right m) 1).
This follows from the definition of evaluation on monomials.
-/
lemma eval_split {d : ℕ}
    (m : Fin (2 * d) →₀ ℕ)
    (a b : EuclideanSpace F (Fin d)) :
    let h_cast : 2 * d = d + d := by rw [two_mul]
    let m_left (m : Fin (2 * d) →₀ ℕ) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => m (Fin.cast h_cast.symm (Fin.castAdd d i)))
    let m_right (m : Fin (2 * d) →₀ ℕ) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => m (Fin.cast h_cast.symm (Fin.natAdd d i)))
    eval ((Fin.append a b) ∘ Fin.cast (by rw [two_mul])) (monomial m 1)
    = eval a (monomial (m_left m) 1) * eval b (monomial (m_right m) 1) := by
  -- We first introduce notations.
  intro h_cast m_left m_right
  simp only [eval_monomial, one_mul]
  rw [Finsupp.prod_fintype, Fintype.prod_equiv (finCongr h_cast) _
  (fun x => ((Fin.append a.1 b.1) x) ^ m ((finCongr h_cast).symm x))]
  · rw [Fin.prod_univ_add]
    congr 1
    · rw [Finsupp.prod_fintype]
      · apply Finset.prod_congr rfl
        intro i _
        · simp [m_left, Fin.append_left]
      · simp only [pow_zero, implies_true]
    · rw [Finsupp.prod_fintype]
      · apply Finset.prod_congr rfl
        intro i _
        simp only [Fin.natAdd_eq_addNat, finCongr_symm, finCongr_apply,
         Finsupp.coe_equivFunOnFinite_symm, m_right]
        rw [← Fin.natAdd_eq_addNat, Fin.append_right]
      · simp only [pow_zero, implies_true]
  · simp [Function.comp_apply, implies_true]
  · intro x
    simp only [Function.comp_apply, pow_zero]
/-
The third preliminary lemma:
We define the matrix M_P_A : A × A → F by
M_P_A(a,b) = eval ((Fin.append a b) ∘ Fin.cast (by rw [two_mul])) P,
where P is a polynomial of degree ≤ 2s + 1. We also consider the bilinear form
Φ_P_A defined by the matrix M_P_A.
Then, if f, g ∈ Ω_F_A_s_orth, we have Φ_P_A(f,g) = 0.
Expanding P into monomials, each monomial has degree ≤ 2s + 1, so at least
one of its parts (involving a or b) has degree ≤ s. Its contribution factors
as a product of two sums. At least one factor vanishes because f and g are
orthogonal to all evaluations of polynomials of degree ≤ s.
This lemma relies on `eval_split`.
-/
lemma bilinear_form_vanishes_on_orthogonal_complement
    {d : ℕ}
    [DecidableEq (EuclideanSpace F (Fin d))]
    (A : Finset (EuclideanSpace F (Fin d)))
    (s : ℕ)
    (p : MvPolynomial (Fin (2 * d)) F)
    (hp_deg : p.totalDegree ≤ 2 * s + 1) :
    let B := Matrix.toBilin (Pi.basisFun F A) (1 : Matrix A A F)
    let Ω_F_A_s_orth := (LinearMap.range (evalMapRestricted A s)).dualAnnihilator.comap B
    let M : Matrix A A F :=
      fun a b => eval ((Fin.append a.1 b.1) ∘ Fin.cast (by rw [two_mul])) p
    let Φ_P_A : (A → F) →ₗ[F] (A → F) →ₗ[F] F := Matrix.toBilin (Pi.basisFun F A) M
    ∀ f ∈ Ω_F_A_s_orth, ∀ g ∈ Ω_F_A_s_orth, Φ_P_A f g = 0 := by
  -- We first introduce notations.
  intros B Ω_F_A_s_orth M Φ_P_A f hf g hg
  -- Now, we expand Φ_P_A f g and rewrite the sum over all monomials in p.
  have : Φ_P_A f g = ∑ a : A, ∑ b : A, f a * M a b * g b := by simp [Φ_P_A, Matrix.toBilin_apply]
  simp only [this, M]
  have hexp : ∀ a b : A,
      f a * (eval ((Fin.append a.1 b.1) ∘ Fin.cast (by rw [two_mul])) p) * g b
      = ∑ m ∈ p.support, f a *
          (eval ((Fin.append a.1 b.1) ∘ Fin.cast (by rw [two_mul]))
            (monomial m (coeff m p))) * g b := by
    intro a b
    conv_lhs => rw [p.as_sum, map_sum]
    rw [Finset.mul_sum, Finset.sum_mul]
  simp only [Finset.univ_eq_attach, hexp]
  have h_swap : ∑ b : A, ∑ a : A, ∑ m ∈ p.support, f a * (eval ((Fin.append a.1 b.1)
      ∘ Fin.cast (by rw [two_mul])) (monomial m (coeff m p))) * g b =
      ∑ b : A, ∑ m ∈ p.support, ∑ a : A,
      f a * (eval ((Fin.append a.1 b.1)
      ∘ Fin.cast (by rw [two_mul])) (monomial m (coeff m p))) * g b := by
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  change ∑ b : A, ∑ a : A, ∑ m ∈ p.support, f a * (eval ((Fin.append a.1 b.1)
  ∘ Fin.cast (by rw [two_mul])) (monomial m (coeff m p))) * g b = 0
  rw [h_swap, Finset.sum_comm]
  -- It then suffices to show that each term in the rewritten sum is 0.
  apply Finset.sum_eq_zero
  intro m hm
  -- For this, we write one summand (a double sum) as a product of
  -- two sums involving only a or b respectively.
  rw [Finset.sum_comm]
  let h_cast : 2 * d = d + d := two_mul _
  let m_left : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (Fin.cast h_cast.symm (Fin.castAdd d i)))
  let m_right : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (Fin.cast h_cast.symm (Fin.natAdd d i)))
  have monomial_eq_smul_monomial (n : Fin (2 * d) →₀ ℕ) (a : F) :
    monomial n a = a • monomial n 1 := by simp [smul_monomial]
  rw [monomial_eq_smul_monomial]
  have h_eq : (∑ a : A, ∑ b : A, f a * (coeff m p *
  ((eval a.1 (monomial m_left 1)) * eval b.1 (monomial m_right 1))) * g b)
  = coeff m p * (∑ a : A, f a * eval a.1 (monomial m_left 1)) *
  (∑ b : A, g b * eval b.1 (monomial m_right 1)) := by
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.univ_eq_attach, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  simp only [Finset.univ_eq_attach] at h_eq
  simp only [Finset.univ_eq_attach, smul_eval]
  convert h_eq
  · exact eval_split _ _ _
  -- It then suffices to prove that one of the two sums in this
  -- product is 0. For this we use the fact that f,g ∈ Ω_F_A_s_orth
  -- and the degree condition on p. Indeed, since p has degree ≤ 2s + 1,
  -- at least one of m_left or m_right has degree ≤ s.
  · have h_deg : m_left.support.sum (fun i => m_left i) +
    m_right.support.sum (fun i => m_right i) ≤ 2 * s + 1 := by
      rw [totalDegree, Finset.sup_le_iff] at hp_deg
      have h_split : m_left.support.sum (fun i => m_left i) +
          m_right.support.sum (fun i => m_right i) = m.sum (fun _ x => x) := by
        change m_left.sum (fun _ x => x) + m_right.sum (fun _ x => x) = m.sum (fun _ x => x)
        simp only [implies_true, Finsupp.sum_fintype _]
        rw [← Equiv.sum_comp (finCongr h_cast).symm, Fin.sum_univ_add]
        rfl
      rw [h_split]
      exact hp_deg m hm
    -- We do a case distinction on which of m_left or m_right
    -- has degree ≤ s.
    rcases le_or_gt (m_left.support.sum (fun i => m_left i)) s with h_left_le | h_left_gt
    · -- Case 1: m_left degree ≤ s, we must have ⟨f, eval monomial m_left⟩
      -- = ∑ x ∈ A.attach, f x * (eval (↑x).ofLp) ((monomial m_left) 1)) = 0
      -- because f ∈ Ω_F_A_s_orth.
      have h_S_left : (∑ a, f a * eval a.1 (monomial m_left 1)) = 0 := by
        let P := monomial m_left (1:F)
        have : P.totalDegree ≤ s := by rwa [totalDegree_monomial _ one_ne_zero  ]
        have hP_in : P ∈ restrictTotalDegree (Fin d) F s := by rwa [mem_restrictTotalDegree]
        let P_res : restrictTotalDegree (Fin d) F s := ⟨P, hP_in⟩
        have h_orth : B f (evalMapRestricted A s P_res) = 0 := by
          rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hf
          exact hf (evalMapRestricted A s P_res) (LinearMap.mem_range_self _ _)
        unfold B at h_orth
        simp only [Matrix.toBilin_apply, Matrix.one_apply, evalMapRestricted,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Pi.basisFun_repr] at h_orth
        convert h_orth
        rfl
      simp only [Finset.univ_eq_attach] at h_S_left
      rw [h_S_left]
      simp only [mul_zero, zero_mul]
    · -- Case 2: m_left degree > s => m_right degree ≤ s and hence, we must
      -- have ⟨g, eval monomial m_right⟩ = ∑ y ∈ A.attach, g y *
      -- (eval (↑y).ofLp) ((monomial m_right) 1)) = 0 because g ∈ Ω_F_A_s_orth.
      have h_right_le : m_right.support.sum (fun i => m_right i) ≤ s := by
        linarith
      have h_S_right : (∑ b, g b * eval b.1 (monomial m_right 1)) = 0 := by
        let P := monomial m_right (1 :F)
        have hP_deg : P.totalDegree ≤ s := by rwa [totalDegree_monomial _ one_ne_zero ]
        have hP_in : P ∈ restrictTotalDegree (Fin d) F s := by
          rwa [mem_restrictTotalDegree]
        have h_orth : B g (evalMapRestricted A s ⟨P, hP_in⟩) = 0 := by
          rw [Submodule.mem_comap, Submodule.mem_dualAnnihilator] at hg
          exact hg (evalMapRestricted A s ⟨P, hP_in⟩) (LinearMap.mem_range_self _ _)
        unfold B at h_orth
        simp only [Matrix.toBilin_apply, Finset.univ_eq_attach,  Matrix.one_apply, mul_ite, mul_one,
          mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_attach] at h_orth
        exact h_orth
      simp only [Finset.univ_eq_attach] at h_S_right
      rw [h_S_right]
      simp only [mul_zero]

/-- The positive-definite case of the polynomial-method argument.
Only this case of the Croot–Lev–Pach lemma is needed for the BBS bound. -/
lemma card_le_dim_of_positive_eval
    {d : ℕ} [LinearOrder F] [IsStrictOrderedRing F]
    (A : Finset (EuclideanSpace F (Fin d))) {s : ℕ}
    (p : MvPolynomial (Fin (2 * d)) F)
    (hp_deg : p.totalDegree ≤ 2 * s + 1) :
    let M : Matrix A A F :=
      fun a b => eval ((Fin.append a.1 b.1) ∘ Fin.cast (by rw [two_mul])) p
    (∀ v : A → F, v ≠ 0 → 0 < ∑ a : A, ∑ b : A, v a * M a b * v b) →
      A.card ≤ dim A s := by
  classical
  intro M hpos
  let B := Matrix.toBilin (Pi.basisFun F A) (1 : Matrix A A F)
  let U := (LinearMap.range (evalMapRestricted A s)).dualAnnihilator.comap B
  have hU : U = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have hz := bilinear_form_vanishes_on_orthogonal_complement A s p hp_deg v hv v hv
    have hzero : (∑ a : A, ∑ b : A, v a * M a b * v b) = 0 := by
      change (Matrix.toBilin (Pi.basisFun F A) M) v v = 0 at hz
      rw [Matrix.toBilin_apply] at hz
      simpa only [Pi.basisFun_repr] using hz
    exact (ne_of_gt (hpos v hne)) hzero
  have hdim := orthogonal_complement_dimension A s
  change A.card = Module.finrank F U + dim A s at hdim
  rw [hU, finrank_bot, zero_add] at hdim
  exact hdim.le

end CrootLevPach

theorem bannai_bannai_stanton_bound_finite {d s : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
  (hS_fin : S.Finite) (hdis : (distanceSet S).Finite) (hs : s = (hdis.toFinset).card) :
  S.encard ≤ Nat.choose (d + s) s := by
  classical
  -- Define the distance set D as a finset.
  let D : Finset ℝ := hdis.toFinset
  -- Define the polynomial P and bound its degree
  -- (this uses previous lemmas: degree_productDistPoly_le).
  let P : MvPolynomial (Fin (2 * d)) ℝ := productDistPoly d D
  have hP_deg : P.totalDegree ≤ 2 * D.card + 1 := by
    have : totalDegree (productDistPoly d D) ≤ 2 * D.card := degree_productDistPoly_le D
    linarith
  -- Define the set A = S as a finset.
  let A : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset
  -- Definition of the matrix M and the quadratic form Q.
  let M : Matrix A A ℝ := fun a b => eval ((Fin.append a.1 b.1) ∘ Fin.cast (by rw [two_mul])) P
  let Q : (A → ℝ) → ℝ := fun v => ∑ a : A, ∑ b : A, v a * M a b * v b
  -- We show that M = (product over r in D of r^2) Id_A
  -- (this uses previous lemmas: eval_distPoly_eq_eval_distPolyFrom
  -- and eval_productDistPolyFrom_ne).
  have h_eval (a c : EuclideanSpace ℝ (Fin d)) : eval (Fin.append a c ∘ Fin.cast (by rw [two_mul]))
    (distPoly d) = eval a (distPolyFrom c) := eval_distPoly_eq_eval_distPolyFrom _ _
  have M_eval (a b : A) : M a b = if a = b then ∏ r ∈ D, r ^ 2  else 0 := by
    simp only [M, P, productDistPoly, map_prod, map_sub, eval_C]
    by_cases hab : a = b
    · rw [if_pos hab]
      simp_all only [P, D, A, distPolyFrom, map_sum, map_pow,
      map_sub, eval_X, eval_C, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, sub_zero]
    · rw [if_neg hab, h_eval]
      -- We want to use our productDistPolyFrom b at a.
      have h_eval_prod : ∏ x ∈ D, (x ^ 2 - (eval a.1) (distPolyFrom b.1))
      = eval a.1 (productDistPolyFrom b.1 D) := by
          simp only [productDistPolyFrom, map_prod, map_sub, map_pow, eval_C]
      rw [h_eval_prod]
      apply eval_productDistPolyFrom_ne a.1 b.1 D
      -- We use the fact that dist(a,b) ∈ D when a ≠ b.
      have h_dist_in_D : dist a.1 b.1 ∈ D := by
        obtain ⟨a_val, a_property⟩ := a
        obtain ⟨b_val, b_property⟩ := b
        simp only [distanceSet, ne_eq, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, D]
        simp only [Set.Finite.mem_toFinset, Subtype.mk.injEq, A] at a_property b_property hab
        use a_val, a_property, b_val, b_property
      exact h_dist_in_D
  -- In this case, Q is positive definite (if A is non-empty).
  have h_Q_definite : A.Nonempty → ∀ v : A → ℝ, v ≠ 0 → Q v > 0 := by
    intro hA_nonempty v hv
    simp only [Q, M_eval, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, P, M, D]
    have h_prod_pos: 0 < ∏ r ∈ D, r ^ 2 := by
      apply Finset.prod_pos
      intro r hr
      rw [sq_pos_iff]
      contrapose! hr
      simp [hr, D, Set.Finite.mem_toFinset, distanceSet]
    apply Finset.sum_pos'
    · ring_nf
      intro a h
      rw [if_pos (Finset.mem_univ a)]
      nlinarith
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
      use a, Finset.mem_univ a
      rw [if_pos (Finset.mem_univ a)]
      have h1 : 0 < v a ^ 2 := sq_pos_of_ne_zero ha
      nlinarith
  -- We can now conclude the proof, by doing a disjunction of
  -- cases (A≠∅) and by applying the Croot-Lev-Pach lemma.
  by_cases hA_empty : A.Nonempty
  · -- We apply the Croot-Lev-Pach lemma (when A non-empty).
    have h_pos := card_le_dim_of_positive_eval A P hP_deg (h_Q_definite hA_empty)
    subst hs
    -- We now use our lemma to bound dim A s.
    rw [Set.Finite.encard_eq_coe_toFinset_card hS_fin]
    exact_mod_cast le_trans h_pos <| dim_le_min_card_and_binom A D.card
  · -- When A is empty the result is trivial.
    have : S = ∅ := by
      simp [A, Set.not_nonempty_iff_eq_empty] at hA_empty
      assumption
    simp only [this, Set.encard_empty, zero_le]


/-- The source's set-valued distance set is exactly the coercion of the
project's finset-valued distance set. Both exclude zero distances. -/
@[simp] theorem distanceSet_coe_finset {M : Type*} [MetricSpace M] (P : Finset M) :
    distanceSet (P : Set M) = (_root_.distanceSet P : Set ℝ) := by
  classical
  ext r
  constructor
  · rintro ⟨x, hx, y, hy, hxy, hr⟩
    exact Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, hr.symm⟩
  · intro hr
    obtain ⟨⟨x, y⟩, hxy, hr⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
    exact ⟨x, hx, y, hy, hne, hr.symm⟩

/-- BBS, using precisely the project's `distinctDistances` definition. -/
theorem card_le_choose_distinctDistances {d : ℕ} (P : Finset (ℝ^d)) :
    P.card ≤ Nat.choose (d + distinctDistances P) (distinctDistances P) := by
  classical
  have hdis : (distanceSet (P : Set (ℝ^d))).Finite := by
    rw [distanceSet_coe_finset]
    exact Finset.finite_toSet _
  have heq : hdis.toFinset = _root_.distanceSet P := by
    apply Finset.coe_injective
    simpa only [Set.Finite.coe_toFinset] using distanceSet_coe_finset P
  have h := bannai_bannai_stanton_bound_finite
    (P : Set (ℝ^d)) P.finite_toSet hdis rfl
  rw [heq, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

/-- The symmetric-binomial form of BBS, convenient for lower bounds. -/
theorem card_le_choose_dimension {d : ℕ} (P : Finset (ℝ^d)) :
    P.card ≤ Nat.choose (d + distinctDistances P) d := by
  rw [Nat.choose_symm_add]
  exact card_le_choose_distinctDistances P

end Erdos1083.BBS

namespace Erdos1083.Lower

/-- The exact BBS binomial lower bound for the attained minimum. -/
theorem le_choose_minimalDistinctDistances (d n : ℕ) (hd : 3 ≤ d) :
    n ≤ Nat.choose (d + minimalDistinctDistances (ℝ^d) n) d := by
  obtain ⟨P, hP, hmin⟩ := Erdos1083.Helpers.minimum_attained d n hd
  simpa only [hP, hmin] using Erdos1083.BBS.card_le_choose_dimension P

/-- A useful power form, using the sharper combinatorial estimate
`choose (s + d) d ≤ (s + 1)^d`. -/
theorem le_minimalDistinctDistances_add_one_pow (d n : ℕ) (hd : 3 ≤ d) :
    n ≤ (minimalDistinctDistances (ℝ^d) n + 1) ^ d := by
  calc
    n ≤ Nat.choose (d + minimalDistinctDistances (ℝ^d) n) d :=
      le_choose_minimalDistinctDistances d n hd
    _ = Nat.choose (minimalDistinctDistances (ℝ^d) n + d) d := by rw [Nat.add_comm]
    _ ≤ (minimalDistinctDistances (ℝ^d) n + 1) ^ d :=
      Nat.choose_add_le_add_one_pow _ _

/-- The weaker power form `n ≤ (s + d)^d`. -/
theorem le_minimalDistinctDistances_add_dimension_pow (d n : ℕ) (hd : 3 ≤ d) :
    n ≤ (minimalDistinctDistances (ℝ^d) n + d) ^ d := by
  exact (le_minimalDistinctDistances_add_one_pow d n hd).trans
    (Nat.pow_le_pow_left (by omega) d)

/-- Taking a real `d`-th root gives `n^(1/d) ≤ s + 1`. -/
theorem rpow_le_minimalDistinctDistances_add_one (d n : ℕ) (hd : 3 ≤ d) :
    (n : ℝ) ^ (1 / (d : ℝ)) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) + 1 := by
  have hreal : (n : ℝ) ≤ ((minimalDistinctDistances (ℝ^d) n : ℝ) + 1) ^ d := by
    exact_mod_cast le_minimalDistinctDistances_add_one_pow d n hd
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg n) hreal
    (show 0 ≤ (1 : ℝ) / (d : ℝ) by positivity)
  simpa only [one_div, Real.pow_rpow_inv_natCast
      (show 0 ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) + 1 by positivity)
      (by omega : d ≠ 0)]
    using hroot

/-- A dimension-independent constant in the exponent-`1/d` lower bound. -/
theorem rpow_div_two_le_minimalDistinctDistances (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (d : ℝ)) / 2 ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  have hs : (1 : ℝ) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) := by
    exact_mod_cast Erdos1083.Helpers.minimum_pos d n hd hn
  have hroot := rpow_le_minimalDistinctDistances_add_one d n hd
  linarith

/-- A dimension-dependent constant follows from the stronger `1 / 2` bound. -/
theorem rpow_div_dimension_add_one_le_minimalDistinctDistances
    (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (d : ℝ)) / ((d : ℝ) + 1) ≤
      (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  have hC : (2 : ℝ) ≤ (d : ℝ) + 1 := by
    exact_mod_cast (show 2 ≤ d + 1 by omega)
  calc
    (n : ℝ) ^ (1 / (d : ℝ)) / ((d : ℝ) + 1) ≤
        (n : ℝ) ^ (1 / (d : ℝ)) / 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (by norm_num) hC
    _ ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) :=
      rpow_div_two_le_minimalDistinctDistances d n hd hn

/-- An unconditional eventual epsilon lower bound with exponent `1/d - ε`.
This does not assert the conjectural exponent `2/d - ε`. -/
theorem eventually_rpow_le_minimalDistinctDistances (d : ℕ) (hd : 3 ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 / (d : ℝ) - ε) ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε :=
    hlim.eventually (Filter.eventually_ge_atTop (2 : ℝ))
  filter_upwards [hlarge, Filter.eventually_ge_atTop (2 : ℕ)] with n hnε hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    (n : ℝ) ^ (1 / (d : ℝ) - ε) =
        (n : ℝ) ^ (1 / (d : ℝ)) / (n : ℝ) ^ ε := Real.rpow_sub hnpos _ _
    _ ≤ (n : ℝ) ^ (1 / (d : ℝ)) / 2 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (by norm_num) hnε
    _ ≤ (minimalDistinctDistances (ℝ^d) n : ℝ) :=
      rpow_div_two_le_minimalDistinctDistances d n hd hn

end Erdos1083.Lower

namespace Erdos1083.Lower

/-- The target epsilon lower bound is established when the error exceeds `1/d`.
The smaller positive errors are not covered by the polynomial bound. -/
theorem eventually_target_bound_of_large_error (d : ℕ) (hd : 3 ≤ d)
    (ε : ℝ) (hε : 1 / (d : ℝ) < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (2 / (d : ℝ) - ε) ≤
        (minimalDistinctDistances (ℝ^d) n : ℝ) := by
  have h := eventually_rpow_le_minimalDistinctDistances d hd
    (ε - 1 / (d : ℝ)) (sub_pos.mpr hε)
  have heq : 1 / (d : ℝ) - (ε - 1 / (d : ℝ)) = 2 / (d : ℝ) - ε := by ring
  simpa only [heq] using h

/-- The unconditional lower and upper estimates proved in this development. -/
theorem two_sided_power_bounds (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    (n : ℝ) ^ (1 / (d : ℝ)) / 2 ≤
        (minimalDistinctDistances (ℝ^d) n : ℝ) ∧
      (minimalDistinctDistances (ℝ^d) n : ℝ) ≤
        (d : ℝ) * (n : ℝ) ^ (2 / (d : ℝ)) := by
  exact ⟨rpow_div_two_le_minimalDistinctDistances d n hd hn,
    Erdos1083.Grid.minimalDistinctDistances_le_rpow (by omega) n⟩

end Erdos1083.Lower
