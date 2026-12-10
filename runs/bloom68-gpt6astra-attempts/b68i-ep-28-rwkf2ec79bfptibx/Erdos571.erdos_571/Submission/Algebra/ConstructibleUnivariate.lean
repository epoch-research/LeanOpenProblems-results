/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.Constructible
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Unary constructible sets: finite bounds and generic points

The coefficient map in `unaryPoints S φ` is allowed to specialize parameters.
The bound `unaryDegreeBound S` is computed from the unspecialized data.  Thus
identically vanishing specialized equations do not invalidate uniformity.
-/

noncomputable section

namespace Erdos571Proof.Constructible

open scoped Polynomial

section Unary

variable {R K : Type*} [CommRing R] [Field K]

/-- Unary point semantics, allowing a noninjective coefficient specialization. -/
def unaryBasicPoints (C : PrimeSpectrum.BasicConstructibleSetData R[X]) (φ : R →+* K) :
    Set K := {z | (∀ j, Polynomial.eval₂ φ z (C.g j) = 0) ∧
      Polynomial.eval₂ φ z C.f ≠ 0}

/-- Finite disjunction of unary basic pieces. -/
def unaryPoints (S : PrimeSpectrum.ConstructibleSetData R[X]) (φ : R →+* K) : Set K :=
  ⋃ C ∈ S, unaryBasicPoints C φ

@[simp]
theorem mem_unaryPoints (S : PrimeSpectrum.ConstructibleSetData R[X]) (φ : R →+* K) (z : K) :
    z ∈ unaryPoints S φ ↔ ∃ C ∈ S, z ∈ unaryBasicPoints C φ := by
  simp [unaryPoints]

/-- A deliberately nonoptimal bound, depending only on unspecialized equations. -/
def unaryDegreeBound (S : PrimeSpectrum.ConstructibleSetData R[X]) : ℕ :=
  ∑ C ∈ S, ∑ j, (C.g j).natDegree

/-- Elementary root counting after a possibly noninjective coefficient map. -/
theorem finite_ncard_eval₂_zero (φ : R →+* K) (p : R[X]) (hp : p.map φ ≠ 0) :
    {z : K | Polynomial.eval₂ φ z p = 0}.Finite ∧
      {z : K | Polynomial.eval₂ φ z p = 0}.ncard ≤ p.natDegree := by
  classical
  have h : {z : K | Polynomial.eval₂ φ z p = 0} =
      ((p.map φ).roots.toFinset : Set K) := by
    ext z
    simp [Polynomial.mem_roots hp, Polynomial.IsRoot.def, Polynomial.eval_map]
  rw [h]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots_map_le_natDegree p)

/-- A basic piece with no surviving equation is cofinite if its inequation survives. -/
theorem unaryBasic_cofinite (φ : R →+* K)
    (C : PrimeSpectrum.BasicConstructibleSetData R[X])
    (hg : ∀ j, (C.g j).map φ = 0) (hf : C.f.map φ ≠ 0) :
    (unaryBasicPoints C φ)ᶜ.Finite := by
  have h : (unaryBasicPoints C φ)ᶜ = {z : K | Polynomial.eval₂ φ z C.f = 0} := by
    ext z
    simp only [unaryBasicPoints, Set.mem_compl_iff, Set.mem_ofPred_eq]
    have he (j) : Polynomial.eval₂ φ z (C.g j) = 0 := by
      rw [← Polynomial.eval_map, hg j, Polynomial.eval_zero]
    simp only [he, implies_true, true_and, not_not]
  rw [h]
  exact (finite_ncard_eval₂_zero φ C.f hf).1

/-- A finite unary basic piece is bounded by the degrees before specialization. -/
theorem unaryBasic_ncard_le [Infinite K] (φ : R →+* K)
    (C : PrimeSpectrum.BasicConstructibleSetData R[X])
    (hC : (unaryBasicPoints C φ).Finite) :
    (unaryBasicPoints C φ).ncard ≤ ∑ j, (C.g j).natDegree := by
  classical
  by_cases hg : ∃ j, (C.g j).map φ ≠ 0
  · obtain ⟨j, hj⟩ := hg
    have hroot := finite_ncard_eval₂_zero φ (C.g j) hj
    exact (Set.ncard_le_ncard (fun z hz => hz.1 j) hroot.1).trans
      (hroot.2.trans (Finset.single_le_sum (fun i _ => Nat.zero_le (C.g i).natDegree) (Finset.mem_univ j)))
  · have hg' : ∀ j, (C.g j).map φ = 0 := by simpa using hg
    by_cases hf : C.f.map φ = 0
    · have he : unaryBasicPoints C φ = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        apply hz.2
        rw [← Polynomial.eval_map, hf, Polynomial.eval_zero]
      simp [he]
    · exact False.elim (Set.infinite_of_finite_compl (unaryBasic_cofinite φ C hg' hf) hC)

/-- Uniform unary finite-fiber bound: the same bound works for every specialization
of the coefficients into every infinite field. -/
theorem unary_ncard_le [Infinite K] (S : PrimeSpectrum.ConstructibleSetData R[X])
    (φ : R →+* K) (hS : (unaryPoints S φ).Finite) :
    (unaryPoints S φ).ncard ≤ unaryDegreeBound S := by
  classical
  refine (S.set_ncard_biUnion_le (fun C => unaryBasicPoints C φ)).trans ?_
  apply Finset.sum_le_sum
  intro C hC
  exact unaryBasic_ncard_le φ C (hS.subset fun z hz => (mem_unaryPoints S φ z).mpr ⟨C, hC, hz⟩)

/-- An infinite unary basic piece has identically zero equations and a nonzero
inequation after specialization. -/
theorem unaryBasic_infinite_equations (φ : R →+* K)
    (C : PrimeSpectrum.BasicConstructibleSetData R[X])
    (hC : (unaryBasicPoints C φ).Infinite) :
    (∀ j, (C.g j).map φ = 0) ∧ C.f.map φ ≠ 0 := by
  constructor
  · intro j
    by_contra hj
    exact hC ((finite_ncard_eval₂_zero φ (C.g j) hj).1.subset fun z hz => hz.1 j)
  · intro hf
    obtain ⟨z, hz⟩ := hC.nonempty
    apply hz.2
    rw [← Polynomial.eval_map, hf, Polynomial.eval_zero]

/-- An infinite unary constructible set contains a basic piece with zero equations
and a nonzero inequation.  This also records the equations needed over extensions. -/
theorem unary_infinite_branch (S : PrimeSpectrum.ConstructibleSetData R[X]) (φ : R →+* K)
    (hS : (unaryPoints S φ).Infinite) :
    ∃ C ∈ S, (∀ j, (C.g j).map φ = 0) ∧ C.f.map φ ≠ 0 := by
  classical
  have h : ∃ C ∈ S, (unaryBasicPoints C φ).Infinite := by
    by_contra hn
    push Not at hn
    exact hS (S.finite_toSet.biUnion hn)
  obtain ⟨C, hC, hi⟩ := h
  exact ⟨C, hC, unaryBasic_infinite_equations φ C hi⟩

/-- A unary constructible set over an infinite field is finite or cofinite. -/
theorem unary_finite_or_cofinite (S : PrimeSpectrum.ConstructibleSetData R[X]) (φ : R →+* K) :
    (unaryPoints S φ).Finite ∨ (unaryPoints S φ)ᶜ.Finite := by
  classical
  by_cases hS : (unaryPoints S φ).Finite
  · exact Or.inl hS
  · obtain ⟨C, hC, hg, hf⟩ := unary_infinite_branch S φ hS
    refine Or.inr ((unaryBasic_cofinite φ C hg hf).subset ?_)
    exact Set.compl_subset_compl.mpr (fun z hz => (mem_unaryPoints S φ z).mpr ⟨C, hC, hz⟩)

end Unary

section Transcendental

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Every element transcendental over the coefficient field lies in the extension
of an infinite unary constructible set. -/
theorem transcendental_mem_unary (S : PrimeSpectrum.ConstructibleSetData K[X])
    (hS : (unaryPoints S (RingHom.id K)).Infinite) (z : Ω) (hz : Transcendental K z) :
    z ∈ unaryPoints S (algebraMap K Ω) := by
  obtain ⟨C, hC, hg, hf⟩ := unary_infinite_branch S (RingHom.id K) hS
  simp only [Polynomial.map_id] at hg hf
  refine (mem_unaryPoints _ _ _).mpr ⟨C, hC, ?_, ?_⟩
  · intro j
    rw [hg j, Polynomial.eval₂_zero]
  · intro he
    exact hz ⟨C.f, hf, he⟩

end Transcendental

section PolynomialConversion

variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Regard the last coordinate as a univariate indeterminate and retain all
parameters in the coefficient ring. -/
def familyPolynomial : MvPolynomial (ι ⊕ Unit) k →ₐ[k] (MvPolynomial ι k)[X] :=
  MvPolynomial.aeval (Sum.elim (fun i => Polynomial.C (MvPolynomial.X i))
    (fun _ => Polynomial.X))

/-- The fixed univariate-polynomial data of a relation with one output coordinate. -/
def unaryFamilyData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ Unit) k)) :
    PrimeSpectrum.ConstructibleSetData (MvPolynomial ι k)[X] :=
  S.map familyPolynomial.toRingHom

theorem eval_familyPolynomial (y : ι → K) (z : K)
    (p : MvPolynomial (ι ⊕ Unit) k) :
    Polynomial.eval₂ (MvPolynomial.aeval y).toRingHom z (familyPolynomial p) =
      MvPolynomial.aeval (Sum.elim y (fun _ => z)) p := by
  have h : (Polynomial.aevalTower (MvPolynomial.aeval y) z).comp
      (familyPolynomial (k := k) (ι := ι)) =
      MvPolynomial.aeval (Sum.elim y (fun _ : Unit => z)) := by
    ext i
    cases i <;> simp [familyPolynomial]
  exact DFunLike.congr_fun h p

/-- Evaluation of the fixed unary family data agrees with tuple semantics after
parameter specialization. -/
theorem mem_unaryFamilyData (S : PrimeSpectrum.ConstructibleSetData
    (MvPolynomial (ι ⊕ Unit) k)) (y : ι → K) (z : K) :
    z ∈ unaryPoints (unaryFamilyData S) (MvPolynomial.aeval y).toRingHom ↔
      Sum.elim y (fun _ : Unit => z) ∈ points S := by
  classical
  have hb (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial (ι ⊕ Unit) k)) :
      z ∈ unaryBasicPoints (C.map familyPolynomial.toRingHom)
          (MvPolynomial.aeval y).toRingHom ↔
        Sum.elim y (fun _ : Unit => z) ∈ basicPoints C := by
    change ((∀ j, Polynomial.eval₂ _ z (familyPolynomial (C.g j)) = 0) ∧
      Polynomial.eval₂ _ z (familyPolynomial C.f) ≠ 0) ↔ _
    simp only [eval_familyPolynomial, mem_basicPoints]
  simp only [mem_unaryPoints, unaryFamilyData, PrimeSpectrum.ConstructibleSetData.map,
    Finset.mem_image, exists_exists_and_eq_and, hb, mem_points]

/-- View a single-coordinate multivariate polynomial as an ordinary polynomial. -/
def linePolynomial : MvPolynomial Unit k →ₐ[k] k[X] :=
  MvPolynomial.aeval (fun _ => Polynomial.X)

/-- Ordinary-polynomial data for a one-dimensional constructible set. -/
def unaryLineData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial Unit k)) :
    PrimeSpectrum.ConstructibleSetData k[X] := S.map linePolynomial.toRingHom

theorem eval_linePolynomial (z : K) (p : MvPolynomial Unit k) :
    Polynomial.eval₂ (algebraMap k K) z (linePolynomial p) =
      MvPolynomial.aeval (fun _ : Unit => z) p := by
  have h : (Polynomial.aeval z).comp (linePolynomial (k := k)) =
      MvPolynomial.aeval (fun _ : Unit => z) := by
    ext i
    simp [linePolynomial]
  exact DFunLike.congr_fun h p

/-- The unary conversion works over arbitrary extensions of the coefficient field. -/
theorem mem_unaryLineData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial Unit k))
    (z : K) : z ∈ unaryPoints (unaryLineData S) (algebraMap k K) ↔
      (fun _ : Unit => z) ∈ points S := by
  classical
  have hb (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial Unit k)) :
      z ∈ unaryBasicPoints (C.map linePolynomial.toRingHom) (algebraMap k K) ↔
        (fun _ : Unit => z) ∈ basicPoints C := by
    change ((∀ j, Polynomial.eval₂ _ z (linePolynomial (C.g j)) = 0) ∧
      Polynomial.eval₂ _ z (linePolynomial C.f) ≠ 0) ↔ _
    simp only [eval_linePolynomial, mem_basicPoints]
  simp only [mem_unaryPoints, unaryLineData, PrimeSpectrum.ConstructibleSetData.map,
    Finset.mem_image, exists_exists_and_eq_and, hb, mem_points]

end PolynomialConversion

end Erdos571Proof.Constructible
