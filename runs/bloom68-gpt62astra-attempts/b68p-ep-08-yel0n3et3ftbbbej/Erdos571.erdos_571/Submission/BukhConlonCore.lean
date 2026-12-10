import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic lemmas for the lower bound

Independent evaluations at distinct edge points bound the transcendence degree
of a marked incidence system. Elimination then gives a nonzero polynomial in
the coefficient and marker variables, bounding the number of possible marker
values outside a coefficient hypersurface. The graph-specific application is
in `Submission.Obstruction`; the last section supplies finite-field counts.
-/

namespace BukhConlonCore
open Finset Fintype MvPolynomial
/-- A bounded-total-degree separator for arbitrary distinct affine nodes. -/
theorem separator {K ι σ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (x : ι → σ → K) (hinj : Function.Injective x) (i : ι) :
    ∃ P : MvPolynomial σ K, P.totalDegree ≤ Fintype.card ι - 1 ∧
      ∀ j, eval (x j) P = if j = i then 1 else 0 := by
  classical
  let s := Finset.univ.erase i
  have hsep (j : ι) (hj : j ∈ s) : ∃ k, x i k ≠ x j k := by
    by_contra! h
    exact (Finset.mem_erase.mp hj).1 (hinj (funext h)).symm
  let f (j : ι) : MvPolynomial σ K := if h : j ∈ s then
      let k := (hsep j h).choose
      C ((x i k - x j k)⁻¹) * (X k - C (x j k)) else 1
  refine ⟨∏ j ∈ s, f j, ?_, ?_⟩
  · calc
      _ ≤ ∑ j ∈ s, (f j).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ s, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [f, dif_pos hj]
        exact (totalDegree_mul _ _).trans (by simpa using totalDegree_sub_C_le (X _ : MvPolynomial σ K) _)
      _ = _ := by simp [s, Finset.card_erase_of_mem]
  · intro j
    rw [map_prod]
    split_ifs with heq
    · subst j
      apply Finset.prod_eq_one
      intro j hj
      have hn := (hsep j hj).choose_spec
      simp [f, hj, sub_ne_zero.mpr hn]
    · apply Finset.prod_eq_zero (i := j) (s := s) (by simpa [s] using heq)
      have hj : j ∈ s := by simpa [s] using heq
      simp [f, hj]
/-- Evaluation rows, expressed in ordinary coefficient coordinates. The box
of monomials works over any field, including small characteristic. -/
theorem evaluation_rows_independent {K ι σ : Type*} [Field K] [Fintype ι] (x : ι → σ → K)
    (hinj : Function.Injective x) (d : ℕ) (hd : Fintype.card ι - 1 ≤ d) :
    LinearIndependent K (fun i (m : {s : σ →₀ ℕ // ∀ a, s a ≤ d}) ↦
      eval (x i) (monomial m.val (1 : K))) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have hrow (m : σ →₀ ℕ) (hm : ∀ a, m a ≤ d) :
      ∑ j, g j * eval (x j) (monomial m (1 : K)) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun hg ⟨m, hm⟩
  obtain ⟨P, hP, hδ⟩ := separator x hinj i
  have hz : ∑ j, g j * eval (x j) P = 0 := by
    conv_lhs => arg 2; intro j; rw [P.as_sum, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro m hm
    have hb (a) := (monomial_le_degreeOf a hm).trans ((degreeOf_le_totalDegree P a).trans (hP.trans hd))
    calc
      _ = coeff m P * ∑ j, g j * eval (x j) (monomial m (1 : K)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [eval_monomial, one_mul]; ring
      _ = _ := by rw [hrow m hb, mul_zero]
  simpa [hδ, mul_ite] using hz

/-- Replicating the evaluation system for independent coefficient blocks
replicates its row rank. -/
theorem independent_blocks {K A J M : Type*} [Field K] [Fintype A] [DecidableEq A]
    [Fintype J] (r : J → M → K) (hr : LinearIndependent K r) :
    LinearIndependent K (fun row : A × J ↦ fun col : A × M ↦
      if row.1 = col.1 then r row.2 col.2 else 0) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg row
  obtain ⟨a, j⟩ := row
  apply Fintype.linearIndependent_iff.mp hr (fun i ↦ g (a, i)) _ j
  ext m
  have h := congrFun hg (a, m)
  simpa [Finset.sum_apply, Pi.smul_apply, Fintype.sum_prod_type, mul_ite, Finset.sum_ite_irrel] using h
end BukhConlonCore

namespace BukhConlonCore
open MvPolynomial
/-- Injectivity of the nested parameter-ring map means *joint*
algebraic independence of the coefficient and marker coordinates. -/
theorem generic_joint {k L σ τ : Type*} [Field k] [Field L] [Algebra k L]
    (g : MvPolynomial τ (MvPolynomial σ k) →ₐ[k] L) (hg : Function.Injective g) :
    AlgebraicIndependent k (Sum.elim (fun i : σ ↦ g (C (X i))) (fun j : τ ↦ g (X j))) := by
  let e := sumAlgEquiv k τ σ
  let f := g.comp e.toAlgHom
  have h := (f.algebraicIndependent_iff (hg.comp e.injective)).mpr (algebraicIndependent_X (τ ⊕ σ) k)
  convert h.comp (Equiv.sumComm σ τ) (Equiv.sumComm σ τ).injective using 1
  ext (i | j) <;> simp [e, f]
end BukhConlonCore

namespace BukhConlonCore
open Cardinal Set
open scoped IntermediateField.algebraAdjoinAdjoin
/-- A family contained in a field generated by `s` elements has at most `s`
algebraically independent members. Types in universe zero suffice for the application. -/
theorem card_le_of_mem_fieldGenerated {k L ι σ : Type} [Field k] [Field L] [Algebra k L]
    [Fintype ι] [Fintype σ] (x : ι → L) (z : σ → L) (hx : AlgebraicIndependent k x)
    (hmem : ∀ i, x i ∈ IntermediateField.adjoin k (range z)) : Fintype.card ι ≤ Fintype.card σ := by
  let E := IntermediateField.adjoin k (range z)
  let A := Algebra.adjoin k (range z)
  let x' : ι → E := fun i ↦ ⟨x i, hmem i⟩
  have hx' : AlgebraicIndependent k x' := AlgebraicIndependent.of_comp E.val hx
  have hr : Algebra.trdeg k A ≤ #σ := by
    let g := MvPolynomial.aeval (R := k) z
    let e : g.range ≃ₐ[k] A := Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k z).symm
    simpa using trdeg_le_of_surjective (e.toAlgHom.comp g.rangeRestrict)
      (e.surjective.comp g.rangeRestrict_surjective)
  have hu : Algebra.trdeg k E ≤ #σ := by
    rwa [← trdeg_add_eq k A (A := E), trdeg_eq_zero_iff.2 (inferInstance : Algebra.IsAlgebraic A E), add_zero]
  have h := hx'.cardinalMk_le_trdeg.trans hu
  simpa using h
/-- The finite transcendence-degree budget. Parameters `c` and markers `y`
are jointly generic. Each marker lies in the field generated by point
coordinates `z`. Independent rows annihilate `c` over that same field. -/
theorem incidence_budget {k L Z C T H : Type} [Field k] [Field L] [Algebra k L]
    [Fintype Z] [Fintype C] [Fintype T] [Fintype H]
    (z : Z → L) (c : C → L) (y : T → L)
    (hy : ∀ i, y i ∈ IntermediateField.adjoin k (range z))
    (hind : AlgebraicIndependent k (Sum.elim c y))
    (rows : H → (C → IntermediateField.adjoin k (range z)))
    (hli : LinearIndependent (IntermediateField.adjoin k (range z)) rows)
    (hzero : ∀ i, Fintype.linearCombination (IntermediateField.adjoin k (range z)) c (rows i) = 0) :
    Fintype.card T + Fintype.card H ≤ Fintype.card Z := by
  classical
  let K := IntermediateField.adjoin k (range z)
  let f : (C → K) →ₗ[K] L := Fintype.linearCombination K c
  let M := LinearMap.range f
  let B := Module.finBasis K M
  let b : Fin (Module.finrank K M) → L := fun j ↦ (B j : M).val
  let w := Sum.elim z b
  let E := IntermediateField.adjoin k (range w)
  have hKE : K ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin k _ ⟨Sum.inl i, rfl⟩
  have hb (j) : b j ∈ E := IntermediateField.subset_adjoin k _ ⟨Sum.inr j, rfl⟩
  have hc (i) : c i ∈ E := by
    have hcM : c i ∈ M := ⟨Pi.single i 1, by simp [f, Fintype.linearCombination_apply_single]⟩
    let ci : M := ⟨c i, hcM⟩
    have hsum : ∑ j, ((B.repr ci j : K) : L) * b j = c i := by
      calc
        _ = ∑ j, M.subtype (B.repr ci j • B j) := rfl
        _ = M.subtype (∑ j, B.repr ci j • B j) := (map_sum M.subtype _ _).symm
        _ = _ := congrArg M.subtype (B.sum_repr ci)
    rw [← hsum]
    exact E.sum_mem fun j _ ↦ E.mul_mem (hKE (B.repr ci j).property) (hb j)
  have hsize := card_le_of_mem_fieldGenerated (Sum.elim c y) w hind (by
    rintro (i | i)
    · exact hc i
    · exact hKE (hy i))
  simp only [Fintype.card_sum, Fintype.card_fin] at hsize
  let rows' : H → LinearMap.ker f := fun i ↦ ⟨rows i, hzero i⟩
  have hi' : LinearIndependent K rows' := LinearIndependent.of_comp (LinearMap.ker f).subtype hli
  have hr := hi'.fintype_card_le_finrank
  have hsum : Module.finrank K M + Module.finrank K (LinearMap.ker f) = Fintype.card C := by
    simpa [M] using f.finrank_range_add_finrank_ker
  omega
end BukhConlonCore

namespace BukhConlonCore
universe u
/-- If the equations encoded by an ideal have no field solution with generic
parameters, a single nonzero parameter polynomial belongs to the ideal. -/
theorem parameter_obstruction {A B : Type u} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) (I : Ideal B)
    (H : ∀ (K : Type u) [Field K] (g : B →+* K),
      I ≤ RingHom.ker g → ¬ Function.Injective (g.comp f)) :
    ∃ a : A, a ≠ 0 ∧ f a ∈ I := by
  classical
  let S := (nonZeroDivisors A).map f.toMonoidHom
  by_contra! hn
  have hd : Disjoint (I : Set B) (S : Set B) := by
    apply Set.disjoint_left.2
    rintro z hz ⟨a, ha, rfl⟩
    exact hn a (mem_nonZeroDivisors_iff_ne_zero.mp ha) hz
  obtain ⟨P, hP, hIP, hdisj⟩ := I.exists_le_prime_disjoint S hd
  let : P.IsPrime := hP
  let Q := B ⧸ P
  let g := (algebraMap Q (FractionRing Q)).comp (Ideal.Quotient.mk P)
  have hi : I ≤ RingHom.ker g := by
    intro z hz
    change algebraMap Q (FractionRing Q) (Ideal.Quotient.mk P z) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hIP hz), map_zero]
  apply H _ g hi
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  change algebraMap Q (FractionRing Q) (Ideal.Quotient.mk P (f a)) = 0 at ha
  have hmem : f a ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp <|
    (IsFractionRing.injective Q (FractionRing Q)) <| ha.trans (map_zero _).symm
  by_contra h0
  exact Set.disjoint_left.mp hdisj hmem ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr h0, rfl⟩
end BukhConlonCore
namespace BukhConlonCore
open Finset Fintype MvPolynomial
/-- Vanishing on an entire finite Cartesian power bounds its side length. -/
theorem grid_card_le {K : Type*} [Field K] {t : ℕ} (S : Finset K)
    {P : MvPolynomial (Fin t) K} (hP : P ≠ 0)
    (h : ∀ y : Fin t → K, (∀ i, y i ∈ S) → eval y P = 0) : S.card ≤ P.totalDegree := by
  classical
  by_cases hs : S.Nonempty
  · have hz := schwartz_zippel_totalDegree hP S
    rw [filter_eq_self.mpr (fun y hy ↦ h y (mem_piFinset.mp hy))] at hz
    have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast card_pos.mpr hs
    have hpow : ((S.card : ℚ≥0) ^ t) ≠ 0 := pow_ne_zero _ hpos.ne'
    simp [hpow] at hz
    have h' := (le_div_iff₀ hpos).mp hz
    exact_mod_cast (by simpa using h' : (S.card : ℚ≥0) ≤ P.totalDegree)
  · simp [not_nonempty_iff_eq_empty.mp hs]

/-- For the clean power alone, only tuples of distinct markers need lift.
A Vandermonde factor handles the diagonals. The intentionally loose `t*t`
bound keeps the statement independent of a field or coefficient choice. -/
theorem grid_card_le_distinct {K : Type*} [Field K] {t : ℕ} (S : Finset K)
    {P : MvPolynomial (Fin t) K} (hP : P ≠ 0)
    (h : ∀ y : Fin t → K, (∀ i, y i ∈ S) → Function.Injective y → eval y P = 0) :
    S.card ≤ P.totalDegree + t*t := by
  classical
  let G (i j : Fin t) := (X i - X j : MvPolynomial (Fin t) K)
  let V := ∏ i : Fin t, ∏ j ∈ Finset.univ.erase i, G i j
  have hV : V ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1 (X_injective he).symm)
  have hd : V.totalDegree ≤ t*t := by
    calc
      _ ≤ ∑ i : Fin t, (∏ j ∈ Finset.univ.erase i, G i j).totalDegree := totalDegree_finsetProd ..
      _ ≤ ∑ _i : Fin t, t := by
        apply Finset.sum_le_sum
        intro i _
        calc
          _ ≤ ∑ j ∈ Finset.univ.erase i, (G i j).totalDegree := totalDegree_finsetProd ..
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum (fun j _ ↦
            (totalDegree_sub _ _).trans (by simp))
          _ ≤ _ := by simp [Finset.card_erase_of_mem]
      _ = _ := by simp
  have hsize : S.card ≤ (P*V).totalDegree := by
    apply grid_card_le S (mul_ne_zero hP hV)
    intro y hy
    rw [map_mul]
    by_cases hi : Function.Injective y
    · simp [h y hy hi]
    · rw [Function.not_injective_iff] at hi
      obtain ⟨i, j, eqv, hn⟩ := hi
      apply mul_eq_zero_of_right
      simp only [V, G, map_prod, map_sub, eval_X]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn.symm, Finset.mem_univ j⟩) (sub_eq_zero.mpr eqv)
  exact hsize.trans ((totalDegree_mul _ _).trans (Nat.add_le_add_left hd _))

/-- Quantitative uniformity for finite Cartesian projections of a marked
incidence problem, from absence of solutions with generic joint parameters.
The exceptional coefficient polynomial and the bound do not depend on the field. -/
theorem uniform_projection {k B : Type} [Field k] [CommRing B] {N t : ℕ}
    (f : MvPolynomial (Fin t) (MvPolynomial (Fin N) k) →+* B) (I : Ideal B)
    (H : ∀ (K : Type) [Field K] (g : B →+* K),
      I ≤ RingHom.ker g → ¬ Function.Injective (g.comp f)) :
    ∃ h : MvPolynomial (Fin N) k, h ≠ 0 ∧ ∃ D : ℕ,
      ∀ (K : Type) [Field K] [Algebra k K] (c : Fin N → K) (S : Finset K),
        aeval c h ≠ 0 →
        (∀ y : Fin t → K, (∀ i, y i ∈ S) → Function.Injective y → ∃ g : B →+* K,
          I ≤ RingHom.ker g ∧ g.comp f = eval₂Hom (aeval c).toRingHom y) → S.card ≤ D := by
  obtain ⟨P, hP, hfP⟩ := parameter_obstruction f I H
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero hP
  refine ⟨P.coeff m, hm, P.totalDegree + t*t, ?_⟩
  intro K _ _ c S hgood hall
  let e := (aeval (R := k) c).toRingHom
  have hn : MvPolynomial.map e P ≠ 0 := by
    intro h0
    apply hgood
    change e (coeff m P) = 0
    simpa only [coeff_map, coeff_zero] using congrArg (coeff m) h0
  have hgrid : S.card ≤ (MvPolynomial.map e P).totalDegree + t*t := by
    apply grid_card_le_distinct S hn
    intro y hy hinj
    obtain ⟨g, hg, he⟩ := hall y hy hinj
    rw [eval_map]
    change eval₂Hom e y P = 0
    rw [← he]
    exact hg hfP
  have hdeg : (MvPolynomial.map e P).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset e P)
  exact hgrid.trans (Nat.add_le_add_right hdeg _)
end BukhConlonCore

namespace BukhConlonCore
/-- Clearing the denominator in the probability `q ^ (-#J)` that all
independent linear evaluation conditions hold on uniform coefficients. -/
theorem count_zero_assignments {K J C : Type*} [Field K] [Finite K] [Fintype J] [Fintype C]
    (A : Matrix J C K) (hi : LinearIndependent K A.row) :
    Nat.card {c : C → K // A.mulVec c = 0} * (Nat.card K) ^ Fintype.card J =
      (Nat.card K) ^ Fintype.card C := by
  change Nat.card (LinearMap.ker A.mulVecLin) * (Nat.card K) ^ Fintype.card J = _
  rw [Module.natCard_eq_pow_finrank (K := K), ← pow_add]
  have he := A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = _ at he
  rw [hi.rank_matrix, Module.finrank_fintype_fun_eq_card] at he
  rw [add_comm, he]
end BukhConlonCore

namespace BukhConlonCore
open Finset Fintype
/-- First and second moment calculation for pairwise independent indicators,
using only finite sums. They need not be jointly independent. -/
theorem indicator_variance_sum {Ω E : Type*} [Fintype Ω] [Fintype E] [DecidableEq E]
    (X : E → Ω → ℝ) (p : ℝ)
    (h₁ : ∀ e, ∑ ω, X e ω = (Fintype.card Ω : ℝ) * p)
    (h₂ : ∀ e f, ∑ ω, X e ω * X f ω = (Fintype.card Ω : ℝ) * (if e = f then p else p^2)) :
    ∑ ω, ((∑ e, X e ω) - Fintype.card E * p)^2 =
      Fintype.card Ω * (Fintype.card E * p) * (1 - p) := by
  classical
  let M : ℝ := Fintype.card Ω
  let m : ℝ := Fintype.card E
  let μ := m*p
  have hmean : ∑ ω, ∑ e, X e ω = M*μ := by
    rw [Finset.sum_comm]; simp [h₁, M, m, μ, nsmul_eq_mul]; ring
  have hsq : ∑ ω, (∑ e, X e ω)^2 = M*(m*p + m*(m-1)*p^2) := by
    calc
      _ = ∑ e, ∑ f, ∑ ω, X e ω * X f ω := by
        simp_rw [pow_two, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro e _; rw [Finset.sum_comm]
      _ = _ := by
        have hij (e f : E) : (Fintype.card Ω : ℝ) * (if e = f then p else p^2) =
            M*p^2 + (if e = f then M*(p-p^2) else 0) := by split_ifs <;> dsimp [M] <;> ring
        simp_rw [h₂, hij, Finset.sum_add_distrib]; simp [m, nsmul_eq_mul]; ring
  have hsplit (ω) : ((∑ e, X e ω) - μ)^2 = (∑ e, X e ω)^2 - (∑ e, X e ω)*(2*μ) + μ^2 := by ring
  change ∑ ω, ((∑ e, X e ω) - μ)^2 = M*μ*(1-p)
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsq, hmean]
  simp [nsmul_eq_mul, μ, M, m]; ring

/-- The finite-sum Chebyshev estimate for the deficient-edge event. -/
theorem few_deficient {Ω : Type*} [Fintype Ω] (Z : Ω → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (A : Finset Ω) (hs : ∀ x ∈ A, Z x < μ/2)
    (hv : ∑ ω, (Z ω - μ)^2 ≤ (Fintype.card Ω : ℝ)*μ) :
    (A.card : ℝ) * μ ≤ 4 * Fintype.card Ω := by
  classical
  have hbound : (A.card : ℝ) * (μ/2)^2 ≤ ∑ ω, (Z ω - μ)^2 := calc
    _ = ∑ _ω ∈ A, (μ/2)^2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ ω ∈ A, (Z ω - μ)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have ht := hs i hi
      nlinarith [sq_nonneg (Z i - μ/2), mul_nonneg (sub_nonneg.mpr ht.le) hμ.le]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
  have h := hbound.trans hv
  apply (le_of_mul_le_mul_right ?_ hμ : (A.card : ℝ)*μ ≤ 4*Fintype.card Ω)
  nlinarith
end BukhConlonCore
