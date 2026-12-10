import FormalConjecturesUtil

/-!
# Constructible sets of algebraically closed points

`IsPointConstructible` means that a set of tuples is the inverse image of finite
constructible data on the prime spectrum under `MvPolynomial.pointToPoint`.
It is closed under Boolean operations, finite unions and intersections, polynomial
preimages, and (over an algebraically closed field) polynomial images.

The point-lifting argument uses the Nullstellensatz. Together with Chevalley's
theorem this gives existential coordinate projection on points, not merely on
prime spectra.
-/

namespace Erdos571Proof

/-- A nonempty basic constructible condition at a prime has a closed point satisfying it.
This is the key point-lifting step for passing from scheme-theoretic Chevalley to
projection of constructible sets of points over an algebraically closed field. -/
theorem exists_point_of_prime_basic
    {K : Type*} [Field K] [IsAlgClosed K]
    {σ : Type*} [Finite σ]
    (P : Ideal (MvPolynomial σ K)) [P.IsPrime]
    (h : MvPolynomial σ K) (hh : h ∉ P) :
    ∃ x : σ → K, x ∈ MvPolynomial.zeroLocus K P ∧ MvPolynomial.eval x h ≠ 0 := by
  classical
  by_contra hn
  have hall : ∀ x ∈ MvPolynomial.zeroLocus K P, MvPolynomial.aeval x h = 0 := by
    intro x hx
    have : MvPolynomial.eval x h = 0 := by
      by_contra he
      exact hn ⟨x, hx, he⟩
    simpa using this
  have hmem : h ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K P) := hall
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P] at hmem
  exact hh hmem

open MvPolynomial PrimeSpectrum Topology

theorem basic_mem_point_iff
    {K : Type*} [Field K] {σ : Type*}
    (C : BasicConstructibleSetData (MvPolynomial σ K)) (x : σ → K) :
    pointToPoint (k := K) x ∈ C.toSet ↔
      (∀ i, eval x (C.g i) = 0) ∧ eval x C.f ≠ 0 := by
  simp [BasicConstructibleSetData.toSet, PrimeSpectrum.zeroLocus, pointToPoint,
    Set.range_subset_iff, aeval_eq_eval]

/-- Chevalley's image on prime spectra agrees with existential projection on
algebraically closed points for constructible sets. This avoids importing a
separate affine-variety dimension or degree API. -/
theorem constructible_image_points
    {K : Type*} [Field K] [IsAlgClosed K]
    {σ τ : Type*} [Finite σ]
    (f : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
    (S : ConstructibleSetData (MvPolynomial σ K)) (x : τ → K) :
    pointToPoint (k := K) x ∈ PrimeSpectrum.comap f.toRingHom '' S.toSet ↔
      ∃ y : σ → K, (∀ i, eval y (f (X i)) = x i) ∧
        pointToPoint (k := K) y ∈ S.toSet := by
  classical
  constructor
  · rintro ⟨P, hP, hPx⟩
    obtain ⟨C, hCS, hPC⟩ := Set.mem_iUnion₂.mp hP
    have hCf : C.f ∉ P.asIdeal := by
      simpa [PrimeSpectrum.zeroLocus] using hPC.2
    obtain ⟨y, hy, hyf⟩ := exists_point_of_prime_basic P.asIdeal C.f hCf
    refine ⟨y, ?_, Set.mem_iUnion₂.mpr ⟨C, hCS, ?_⟩⟩
    · intro i
      have hi : f (X i - MvPolynomial.C (x i)) ∈ P.asIdeal := by
        have h := congrArg PrimeSpectrum.asIdeal hPx
        change Ideal.comap f.toRingHom P.asIdeal = MvPolynomial.vanishingIdeal K {x} at h
        change X i - MvPolynomial.C (x i) ∈
          Ideal.comap f.toRingHom P.asIdeal
        rw [h]
        simp
      have hh := hy _ hi
      simpa [sub_eq_zero] using hh
    · rw [basic_mem_point_iff]
      refine ⟨fun i ↦ ?_, hyf⟩
      exact hy _ (hPC.1 ⟨i, rfl⟩)
  · rintro ⟨y, hy, hS⟩
    refine ⟨pointToPoint (k := K) y, hS, ?_⟩
    have hev : (MvPolynomial.aeval y).comp f = MvPolynomial.aeval x := by
      ext i
      simpa using hy i
    apply PrimeSpectrum.ext
    ext p
    change f p ∈ MvPolynomial.vanishingIdeal K {y} ↔
      p ∈ MvPolynomial.vanishingIdeal K {x}
    simp only [mem_vanishingIdeal_singleton_iff]
    change ((MvPolynomial.aeval y).comp f) p = 0 ↔ MvPolynomial.aeval x p = 0
    rw [hev]

/-- A set of tuples is constructible if it is defined by finite constructible
prime-spectrum data. Equivalently, it is a finite union of finite systems of
polynomial equations with one polynomial inequation. -/
def IsPointConstructible {K σ : Type*} [Field K] (S : Set (σ → K)) : Prop :=
  ∃ C : ConstructibleSetData (MvPolynomial σ K),
    S = {x | pointToPoint (k := K) x ∈ C.toSet}

variable {K σ τ ι : Type*} [Field K]

/-- Evaluating a polynomial map commutes with passage to its evaluation prime. -/
theorem pointToPoint_comap (f : MvPolynomial τ K →ₐ[K] MvPolynomial σ K)
    (y : σ → K) :
    PrimeSpectrum.comap f.toRingHom (pointToPoint (k := K) y) =
      pointToPoint (k := K) (fun i ↦ eval y (f (X i))) := by
  have hev : (MvPolynomial.aeval y).comp f =
      MvPolynomial.aeval (fun i ↦ eval y (f (X i))) := by
    ext i
    simp
  apply PrimeSpectrum.ext
  ext p
  change f p ∈ MvPolynomial.vanishingIdeal K {y} ↔
    p ∈ MvPolynomial.vanishingIdeal K {fun i ↦ eval y (f (X i))}
  simp only [mem_vanishingIdeal_singleton_iff]
  change ((MvPolynomial.aeval y).comp f) p = 0 ↔
    MvPolynomial.aeval (fun i ↦ eval y (f (X i))) p = 0
  rw [hev]

namespace IsPointConstructible

/-- Pull back a topologically constructible subset of the prime spectrum. -/
theorem of_isConstructible {T : Set (PrimeSpectrum (MvPolynomial σ K))}
    (hT : IsConstructible T) :
    IsPointConstructible {x : σ → K | pointToPoint (k := K) x ∈ T} := by
  obtain ⟨C, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hT
  exact ⟨C, rfl⟩

protected theorem empty : IsPointConstructible (∅ : Set (σ → K)) := by
  refine ⟨∅, ?_⟩
  simp [ConstructibleSetData.toSet]

protected theorem univ : IsPointConstructible (Set.univ : Set (σ → K)) := by
  simpa using (of_isConstructible (K := K) (σ := σ) IsConstructible.univ)

theorem union {S T : Set (σ → K)} (hS : IsPointConstructible S)
    (hT : IsPointConstructible T) : IsPointConstructible (S ∪ T) := by
  obtain ⟨C, rfl⟩ := hS
  obtain ⟨D, rfl⟩ := hT
  exact of_isConstructible (C.isConstructible_toSet.union D.isConstructible_toSet)

theorem inter {S T : Set (σ → K)} (hS : IsPointConstructible S)
    (hT : IsPointConstructible T) : IsPointConstructible (S ∩ T) := by
  obtain ⟨C, rfl⟩ := hS
  obtain ⟨D, rfl⟩ := hT
  exact of_isConstructible (C.isConstructible_toSet.inter D.isConstructible_toSet)

theorem compl {S : Set (σ → K)} (hS : IsPointConstructible S) :
    IsPointConstructible Sᶜ := by
  obtain ⟨C, rfl⟩ := hS
  exact of_isConstructible C.isConstructible_toSet.compl

theorem sdiff {S T : Set (σ → K)} (hS : IsPointConstructible S)
    (hT : IsPointConstructible T) : IsPointConstructible (S \ T) :=
  hS.inter hT.compl

theorem iUnion [Finite ι] {S : ι → Set (σ → K)}
    (hS : ∀ i, IsPointConstructible (S i)) : IsPointConstructible (⋃ i, S i) := by
  classical
  choose C hC using hS
  have h := of_isConstructible (IsConstructible.iUnion fun i ↦ (C i).isConstructible_toSet)
  convert h using 1
  ext x
  simp only [hC, Set.mem_iUnion, Set.mem_ofPred_eq]

theorem iInter [Finite ι] {S : ι → Set (σ → K)}
    (hS : ∀ i, IsPointConstructible (S i)) : IsPointConstructible (⋂ i, S i) := by
  classical
  choose C hC using hS
  have h := of_isConstructible (IsConstructible.iInter fun i ↦ (C i).isConstructible_toSet)
  convert h using 1
  ext x
  simp only [hC, Set.mem_iInter, Set.mem_ofPred_eq]

/-- A polynomial equation is constructible. -/
theorem eq_zero (p : MvPolynomial σ K) :
    IsPointConstructible {x | eval x p = 0} := by
  let B : BasicConstructibleSetData (MvPolynomial σ K) := ⟨1, 1, fun _ ↦ p⟩
  refine ⟨{B}, ?_⟩
  ext x
  simp [ConstructibleSetData.toSet, basic_mem_point_iff, B]

/-- A polynomial inequation is constructible. -/
theorem ne_zero (p : MvPolynomial σ K) :
    IsPointConstructible {x | eval x p ≠ 0} :=
  (eq_zero p).compl

/-- Equality of two polynomial functions is constructible. -/
theorem eq (p q : MvPolynomial σ K) :
    IsPointConstructible {x | eval x p = eval x q} := by
  simpa only [map_sub, sub_eq_zero] using eq_zero (p - q)

/-- Inequality of two polynomial functions is constructible. -/
theorem ne (p q : MvPolynomial σ K) :
    IsPointConstructible {x | eval x p ≠ eval x q} := (eq p q).compl

/-- Constructible sets are preserved by inverse images of polynomial maps. -/
theorem polynomial_preimage {S : Set (σ → K)} (hS : IsPointConstructible S)
    (f : σ → MvPolynomial τ K) :
    IsPointConstructible ((fun y i ↦ eval y (f i)) ⁻¹' S) := by
  obtain ⟨C, rfl⟩ := hS
  refine ⟨C.map (MvPolynomial.aeval f).toRingHom, ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ConstructibleSetData.toSet_map]
  rw [pointToPoint_comap]
  simp

/-- Polynomial images are constructible over an algebraically closed field.
Both source and target have finitely many coordinates. -/
theorem polynomial_image [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set (σ → K)} (hS : IsPointConstructible S)
    (f : τ → MvPolynomial σ K) :
    IsPointConstructible ((fun y i ↦ eval y (f i)) '' S) := by
  let F : MvPolynomial τ K →ₐ[K] MvPolynomial σ K := MvPolynomial.aeval f
  have hF : F.toRingHom.FinitePresentation := by
    apply RingHom.FinitePresentation.of_finiteType.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap K (MvPolynomial τ K))
    change ((F : MvPolynomial τ K →+* MvPolynomial σ K).comp
      (algebraMap K (MvPolynomial τ K))).FiniteType
    rw [F.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨C, rfl⟩ := hS
  have h := of_isConstructible
    (PrimeSpectrum.isConstructible_comap_image hF C.isConstructible_toSet)
  convert h using 1
  ext x
  rw [Set.mem_ofPred_eq, constructible_image_points]
  simp only [F, aeval_X, Set.mem_image, Set.mem_ofPred_eq, funext_iff]
  exact exists_congr fun y ↦ and_comm

/-- Existential quantification over a finite block of coordinates preserves
constructibility. This is Chevalley's theorem on algebraically closed points. -/
theorem exists_coordinates [IsAlgClosed K] [Finite σ] [Finite τ]
    {S : Set ((σ ⊕ τ) → K)} (hS : IsPointConstructible S) :
    IsPointConstructible {z : σ → K | ∃ x : τ → K, Sum.elim z x ∈ S} := by
  have h := hS.polynomial_image (fun i : σ ↦ X (Sum.inl i))
  convert h using 1
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_image, eval_X]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Sum.elim z x, hx, rfl⟩
  · rintro ⟨y, hy, hyz⟩
    refine ⟨fun j ↦ y (Sum.inr j), ?_⟩
    have he : Sum.elim z (fun j ↦ y (Sum.inr j)) = y := by
      funext i
      cases i with
      | inl i => exact (congrFun hyz i).symm
      | inr i => rfl
    rwa [he]

end IsPointConstructible

end Erdos571Proof
