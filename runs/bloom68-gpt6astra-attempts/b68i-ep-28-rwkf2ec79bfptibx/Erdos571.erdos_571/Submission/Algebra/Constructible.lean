/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.ConstructibleLifting

/-!
# Constructible tuple sets and extension-compatible projection

`points S` interprets Mathlib's finite constructible data at tuples, using the
prime kernel of `MvPolynomial.eval₂ (algebraMap k K) x`.  Variable types may be
any finite types; in particular this applies to `Fin n` and to sum types of
parameters and outputs.

`imageData` and `projection` are chosen from Chevalley's theorem **before** an
extension field is supplied.  Their correctness theorems are universe-polymorphic
in the algebraically closed extension.  Thus the same data, with coefficients in
`k`, works in every such extension, rather than data being recomputed after
specialization.

## Main interfaces

* `point_asIdeal` identifies `point x` with the kernel of `eval₂Hom`.
* `mem_points_iff` gives the finite disjunction of equations and inequations.
* `exists_projection_uniform c S` has the quantifier order `∃ T, ∀ K, ∀ y, ...`.
  The stronger named choice `projection c S` has no `K` argument at all.
* `fiber S y` uses sum-indexed variables: it is the set of `x` for which
  `Sum.elim y x ∈ points S`.
* `mem_fiberData_iff` interprets the specialized data over any compatible field
  tower `k → K → L`, transporting the parameters along `algebraMap K L`.
* `generic_exclusion_hypersurface` supplies a single nonzero equation for a
  constructible spectral set that misses the generic point of a domain.
-/

noncomputable section

namespace Erdos571Proof.Constructible

universe w

open MvPolynomial

section Points

variable {k K σ : Type*} [CommRing k] [Field K] [Algebra k K]

/-- The prime kernel of evaluation at a tuple. -/
def point (x : σ → K) : PrimeSpectrum (MvPolynomial σ k) := algPoint (aeval x)

/-- Field-valued tuple semantics for a basic constructible piece. -/
def basicPoints (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ k)) :
    Set (σ → K) := {x | point x ∈ C.toSet}

/-- Field-valued tuple semantics for finite constructible data. -/
def points (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    Set (σ → K) := {x | point x ∈ S.toSet}

/-- The semantics uses exactly the kernel of `eval₂` with the structure map on coefficients. -/
theorem point_asIdeal (x : σ → K) : (point (k := k) x).asIdeal =
    RingHom.ker (eval₂Hom (algebraMap k K) x) := rfl

@[simp]
theorem mem_point {x : σ → K} {p : MvPolynomial σ k} :
    p ∈ (point x).asIdeal ↔ aeval x p = 0 := Iff.rfl

@[simp]
theorem mem_basicPoints (C : PrimeSpectrum.BasicConstructibleSetData (MvPolynomial σ k))
    (x : σ → K) : x ∈ basicPoints C ↔
      (∀ j, aeval x (C.g j) = 0) ∧ aeval x C.f ≠ 0 := by
  simp [basicPoints, PrimeSpectrum.BasicConstructibleSetData.toSet,
    PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff]

@[simp]
theorem mem_points (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k))
    (x : σ → K) : x ∈ points S ↔ ∃ C ∈ S, x ∈ basicPoints C := by
  simp [points, basicPoints, PrimeSpectrum.ConstructibleSetData.toSet]

theorem mem_points_iff (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k))
    (x : σ → K) : x ∈ points S ↔
      ∃ C ∈ S, (∀ j, aeval x (C.g j) = 0) ∧ aeval x C.f ≠ 0 := by
  simp

/-- Polynomial coordinate maps on field-valued tuples. -/
def mapPoint {ι : Type*} (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (x : σ → K) : ι → K := fun i => aeval x (f (X i))

@[simp]
theorem aeval_mapPoint {ι : Type*} (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (x : σ → K) : aeval (mapPoint f x) = (aeval x).comp f :=
  (aeval_unique ((aeval x).comp f)).symm

@[simp]
theorem comap_point {ι : Type*} (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (x : σ → K) : PrimeSpectrum.comap f.toRingHom (point x) = point (mapPoint f x) := by
  simp only [point, aeval_mapPoint, comap_algPoint]

/-- Tuple semantics is preserved and reflected by extension of the value field. -/
theorem mem_points_comp_iff {L : Type*} [Field L] [Algebra k L]
    (e : K →ₐ[k] L) (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k))
    (x : σ → K) : (e ∘ x) ∈ points S ↔ x ∈ points S := by
  simp only [mem_points_iff]
  have he (p : MvPolynomial σ k) : aeval (e ∘ x) p = e (aeval x p) := by
    simpa only [Function.comp_def] using (comp_aeval_apply x e p).symm
  have hz (a : K) : e a = 0 ↔ a = 0 := map_eq_zero_iff e e.injective
  simp only [he, ne_eq, hz]

end Points

section Fibers

variable {k K ι σ : Type*} [CommRing k] [Field K] [Algebra k K]

/-- A fiber of a fixed constructible relation; `ι` indexes parameters and `σ`
indexes the output coordinates. -/
def fiber (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) : Set (σ → K) := {x | Sum.elim y x ∈ points S}

/-- Substitute parameter values while leaving the output variables free. -/
def specializeParameters (y : ι → K) :
    MvPolynomial (ι ⊕ σ) k →ₐ[k] MvPolynomial σ K :=
  aeval (Sum.elim (fun i => C (y i)) X)

/-- The constructible data of a specialized fiber, now over its parameter field. -/
def fiberData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K) :=
  S.map (specializeParameters y).toRingHom

/-- Parameter specialization is compatible with every extension of the value field. -/
theorem aeval_specializeParameters {L : Type*} [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (y : ι → K) (x : σ → L)
    (p : MvPolynomial (ι ⊕ σ) k) :
    aeval x (specializeParameters y p) =
      aeval (Sum.elim (algebraMap K L ∘ y) x) p := by
  have h : ((aeval x).restrictScalars k).comp (specializeParameters (σ := σ) y) =
      aeval (Sum.elim (algebraMap K L ∘ y) x) := by
    ext i
    cases i <;> simp [specializeParameters]
  exact DFunLike.congr_fun h p

/-- The specialized fiber data also describes the fiber in every compatible
extension, not only in the parameter field. -/
theorem mem_fiberData_iff {L : Type*} [Field L] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (x : σ → L) :
    x ∈ points (fiberData S y) ↔
      x ∈ fiber S (algebraMap K L ∘ y) := by
  change point x ∈ (S.map (specializeParameters y).toRingHom).toSet ↔
    point (Sum.elim (algebraMap K L ∘ y) x) ∈ S.toSet
  rw [PrimeSpectrum.ConstructibleSetData.toSet_map, Set.mem_preimage]
  have h : PrimeSpectrum.comap (specializeParameters (k := k) y).toRingHom (point x) =
      point (Sum.elim (algebraMap K L ∘ y) x) := by
    ext p
    change aeval x (specializeParameters y p) = 0 ↔ _
    rw [aeval_specializeParameters]
    rfl
  rw [h]

@[simp]
theorem points_fiberData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) : points (fiberData S y) = fiber S y := by
  ext x
  simpa using mem_fiberData_iff S y x

end Fibers

section Projection

variable {k ι σ : Type*} [Field k] [Finite ι] [Finite σ]

omit [Finite ι] in
/-- Every polynomial map between finite-dimensional affine spaces is finite type. -/
theorem finiteType_polynomialMap (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k) :
    f.FiniteType := by
  apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap k (MvPolynomial ι k))
  change (f.toRingHom.comp (algebraMap k (MvPolynomial ι k))).FiniteType
  rw [show f.toRingHom.comp (algebraMap k (MvPolynomial ι k)) =
    algebraMap k (MvPolynomial σ k) from f.comp_algebraMap]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- Spectral Chevalley, with no value field among the inputs. -/
theorem exists_imageData (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    ∃ T : PrimeSpectrum.ConstructibleSetData (MvPolynomial ι k),
      T.toSet = PrimeSpectrum.comap f.toRingHom '' S.toSet := by
  apply PrimeSpectrum.exists_constructibleSetData_iff.mpr
  exact PrimeSpectrum.isConstructible_comap_image
    (RingHom.FinitePresentation.of_finiteType.mp (finiteType_polynomialMap f))
    S.isConstructible_toSet

/-- Fixed constructible image data over the coefficient field. -/
noncomputable def imageData (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    PrimeSpectrum.ConstructibleSetData (MvPolynomial ι k) :=
  Classical.choose (exists_imageData f S)

theorem imageData_toSet (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    (imageData f S).toSet = PrimeSpectrum.comap f.toRingHom '' S.toSet :=
  Classical.choose_spec (exists_imageData f S)

/-- Pointwise Chevalley with a prescribed target tuple.  The datum `imageData f S`
is independent of `K`. -/
theorem mem_imageData_iff {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (f : MvPolynomial ι k →ₐ[k] MvPolynomial σ k)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) (y : ι → K) :
    y ∈ points (imageData f S) ↔ ∃ x ∈ points S, mapPoint f x = y := by
  change point y ∈ (imageData f S).toSet ↔ _
  rw [imageData_toSet]
  constructor
  · intro hy
    obtain ⟨q, hq, hqS⟩ := exists_point_mem_of_mem_image f (finiteType_polynomialMap f)
      (aeval y) S hy
    refine ⟨q ∘ X, ?_, ?_⟩
    · change algPoint (aeval (q ∘ X)) ∈ S.toSet
      rwa [← aeval_unique q]
    · funext i
      have hi := DFunLike.congr_fun hq (X i)
      simpa only [AlgHom.comp_apply, aeval_X, mapPoint, ← aeval_unique q] using hi
  · rintro ⟨x, hx, hxy⟩
    exact ⟨point x, hx, (comap_point f x).trans (congrArg point hxy)⟩

/-- Fixed data for projection/repetition of coordinates along `c`.  Injectivity of
`c` is not required. -/
noncomputable def projection (c : ι → σ)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    PrimeSpectrum.ConstructibleSetData (MvPolynomial ι k) := imageData (rename c) S

/-- Coordinate projection commutes with every algebraically closed extension of
`k`, using one and the same constructible datum over `k`. -/
theorem mem_projection_iff {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (c : ι → σ) (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) (y : ι → K) :
    y ∈ points (projection c S) ↔ ∃ x ∈ points S, x ∘ c = y := by
  have hm (x : σ → K) : mapPoint (rename (R := k) c) x = x ∘ c := by
    funext i
    simp [mapPoint]
  simpa only [projection, hm] using mem_imageData_iff (rename c) S y

/-- Image-of-sets version of the same extension-compatible projection theorem. -/
theorem points_projection {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (c : ι → σ) (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    points (projection c S) = (fun x : σ → K => x ∘ c) '' points S := by
  ext y
  exact mem_projection_iff c S y

/-- Explicit uniform existential form: a single datum over `k` describes the
projection over every algebraically closed extension in any fixed universe. -/
theorem exists_projection_uniform (c : ι → σ)
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ k)) :
    ∃ T : PrimeSpectrum.ConstructibleSetData (MvPolynomial ι k),
      ∀ (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] (y : ι → K),
        y ∈ points T ↔ ∃ x ∈ points S, x ∘ c = y := by
  refine ⟨projection c S, ?_⟩
  intro K _ _ _ y
  exact mem_projection_iff c S y

end Projection

open Finset

/-- A constructible subset of the spectrum of a domain that misses the generic
point lies in one nonzero hypersurface.  This supplies the specialization
certificate without any finite-field point-count theorem.  Incorporated from
`LowerRouteAudit.generic_exclusion_hypersurface` in the research
`erdos571-research/Lower-audit.lean`. -/
theorem generic_exclusion_hypersurface {R : Type*} [CommRing R] [IsDomain R]
    (S : PrimeSpectrum.ConstructibleSetData R)
    (h : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∉ S.toSet) :
    ∃ D : R, D ≠ 0 ∧ ∀ p ∈ S.toSet, D ∈ p.asIdeal := by
  classical
  have branch (C : S) : ∃ d : R, d ≠ 0 ∧ ∀ p ∈ C.val.toSet, d ∈ p.asIdeal := by
    by_cases hf : C.val.f = 0
    · refine ⟨1, one_ne_zero, ?_⟩
      intro p hp
      exfalso
      exact hp.2 (by simp [hf])
    · have hg : ∃ j, C.val.g j ≠ 0 := by
        by_contra hn
        apply h
        refine Set.mem_iUnion₂.mpr ⟨C.val, C.property, ?_⟩
        simp only [PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
          PrimeSpectrum.mem_zeroLocus, Set.range_subset_iff, Set.singleton_subset_iff]
        exact ⟨fun j => not_not.mp (fun hgj => hn ⟨j, hgj⟩), hf⟩
      obtain ⟨j, hj⟩ := hg
      refine ⟨C.val.g j, hj, ?_⟩
      intro p hp
      exact hp.1 (Set.mem_range_self j)
  choose d hd hmem using branch
  refine ⟨∏ C, d C, Finset.prod_ne_zero_iff.mpr (fun C _ => hd C), ?_⟩
  intro p hp
  obtain ⟨C, hC, hpC⟩ := Set.mem_iUnion₂.mp hp
  exact p.asIdeal.mem_of_dvd (Finset.dvd_prod_of_mem d (mem_univ (⟨C, hC⟩ : S)))
    (hmem ⟨C, hC⟩ p hpC)



end Erdos571Proof.Constructible
