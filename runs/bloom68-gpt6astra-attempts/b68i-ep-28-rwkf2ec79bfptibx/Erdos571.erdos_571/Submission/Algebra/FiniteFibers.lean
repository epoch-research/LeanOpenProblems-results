/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.Algebra.ConstructibleUnivariate
import Mathlib.Data.Fintype.Pi
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Uniform finite fibers and independent samples from infinite fibers

Parameters and output coordinates are indexed by finite types `ι` and `σ`.
In particular one may take `ι = Fin p` and `σ = Fin m`.

The bound `finiteFiberBound S` is chosen from the original relation over `k`,
retaining all parameters during each coordinate projection.  It is independent
both of the parameter tuple and of the algebraically closed extension.

## Main interfaces

For `S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)`:

* `fiber_ncard_le S y hy` bounds a finite fiber by `finiteFiberBound S`.
  Here `[Field k] [Finite ι] [Fintype σ] [Field K] [Algebra k K] [IsAlgClosed K]`.
* `exists_uniform_fiber_bound S` returns `∃ B ≥ 1, ∀ y, (fiber S y).Finite →
  (fiber S y).ncard ≤ B`.  `exists_uniform_fiber_bound_all_extensions` places
  even the extension field under this one existential bound.
* `infinite_fiber_coordinate_lifts S y hy` gives a coordinate with cofinite image
  over `K` and a witness in the extended fiber at every coordinate value
  transcendental over `K`.  The extension is any algebraically closed `Ω` with
  compatible algebra structures, `[IsScalarTower k K Ω]`.
* `exists_fiber_samples_with_coordinates` lifts any prescribed algebraically
  independent family in such an `Ω`.
* `exists_independent_fiber_samples S y hy s` supplies `Fin s` samples in the
  explicit `SampleField K s`, whose selected coordinates are algebraically
  independent over `K`.  No overfield-existence hypothesis is left to the caller.

The infinite-fiber interfaces need only `[Finite σ]`; after specialization the
parameter index type need not be finite.  All field and index universes are
polymorphic.  No assertion here concerns counts of finite-field rational points.
-/

noncomputable section

namespace Erdos571Proof.Constructible

universe w

section FiniteSets

variable {σ K : Type*}

/-- The scalar image of the `i`th coordinate of a tuple set. -/
def coordinateImage (A : Set (σ → K)) (i : σ) : Set K := (fun x => x i) '' A

/-- A finite tuple set has size at most the product of the sizes of its coordinate images. -/
theorem ncard_le_prod_coordinateImage [Fintype σ] (A : Set (σ → K)) (hA : A.Finite) :
    A.ncard ≤ ∏ i, (coordinateImage A i).ncard := by
  classical
  let (i : σ) : Fintype (coordinateImage A i) := (hA.image (fun x => x i)).fintype
  let f : A → ∀ i, coordinateImage A i := fun x i => ⟨x.val i, ⟨x.val, x.property, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i)
  calc
    A.ncard = Nat.card A := by rw [Nat.card_coe_set_eq]
    _ ≤ Nat.card (∀ i, coordinateImage A i) := Nat.card_le_card_of_injective f hf
    _ = ∏ i, (coordinateImage A i).ncard := by
      rw [Nat.card_pi]
      simp only [Nat.card_coe_set_eq]

/-- In finitely many coordinates, an infinite tuple set has an infinite coordinate image. -/
theorem exists_infinite_coordinateImage [Finite σ] (A : Set (σ → K)) (hA : A.Infinite) :
    ∃ i, (coordinateImage A i).Infinite := by
  by_contra hn
  push Not at hn
  apply hA
  apply (Set.Finite.pi hn).subset
  intro x hx i _
  exact ⟨x, hx, rfl⟩

end FiniteSets

section UniformBound

variable {k ι σ : Type*} [Field k] [Finite ι] [Fintype σ]

/-- Project to the parameter tuple together with the `i`th output coordinate.
This datum is fixed before parameter values are chosen. -/
def coordinateFamily
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)) (i : σ) :
    PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ Unit) k) :=
  projection (Sum.elim Sum.inl (fun _ : Unit => Sum.inr i)) S

/-- The parameter-retaining coordinate projection has precisely the intended fibers. -/
theorem mem_coordinateFamily_iff {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (i : σ) (z : K) :
    Sum.elim y (fun _ : Unit => z) ∈ points (coordinateFamily S i) ↔
      z ∈ coordinateImage (fiber S y) i := by
  rw [coordinateFamily, mem_projection_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    have hy (j : ι) : u (Sum.inl j) = y j := congrFun h (Sum.inl j)
    have hz : u (Sum.inr i) = z := congrFun h (Sum.inr ())
    refine ⟨fun j => u (Sum.inr j), ?_, hz⟩
    change Sum.elim y (fun j => u (Sum.inr j)) ∈ points S
    have he : Sum.elim y (fun j => u (Sum.inr j)) = u := by
      funext j
      cases j with
      | inl j => exact (hy j).symm
      | inr j => rfl
    rwa [he]
  · rintro ⟨x, hx, hxi⟩
    refine ⟨Sum.elim y x, hx, ?_⟩
    funext j
    cases j <;> simp [hxi]

/-- Fixed ordinary-polynomial data for a parameter-retaining coordinate projection. -/
def coordinateUnaryData
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)) (i : σ) :
    PrimeSpectrum.ConstructibleSetData (Polynomial (MvPolynomial ι k)) :=
  unaryFamilyData (coordinateFamily S i)

theorem coordinateImage_fiber_eq_unaryPoints {K : Type*}
    [Field K] [Algebra k K] [IsAlgClosed K]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (i : σ) :
    coordinateImage (fiber S y) i =
      unaryPoints (coordinateUnaryData S i) (MvPolynomial.aeval y).toRingHom := by
  ext z
  exact ((mem_unaryFamilyData (coordinateFamily S i) y z).trans
    (mem_coordinateFamily_iff S y i z)).symm

/-- A uniform finite-fiber bound determined solely by the original constructible
relation.  The formula need not be effective or optimal. -/
def finiteFiberBound (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)) : ℕ :=
  ∏ i, unaryDegreeBound (coordinateUnaryData S i)

/-- Every finite fiber is bounded, including exceptional parameter values where
some or all of the specialized equations vanish identically. -/
theorem fiber_ncard_le {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (hy : (fiber S y).Finite) :
    (fiber S y).ncard ≤ finiteFiberBound S := by
  classical
  refine (ncard_le_prod_coordinateImage (fiber S y) hy).trans ?_
  unfold finiteFiberBound
  apply Finset.prod_le_prod'
  intro i _
  have hi : (coordinateImage (fiber S y) i).Finite := hy.image (fun x : σ → K => x i)
  rw [coordinateImage_fiber_eq_unaryPoints] at hi ⊢
  exact unary_ncard_le _ _ hi

/-- Convenient existential interface for a fixed algebraically closed value field.
The proof actually uses the stronger extension-independent bound `finiteFiberBound`. -/
theorem exists_uniform_fiber_bound {K : Type*} [Field K] [Algebra k K] [IsAlgClosed K]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ y : ι → K, (fiber S y).Finite → (fiber S y).ncard ≤ B := by
  refine ⟨max 1 (finiteFiberBound S), le_max_left _ _, ?_⟩
  intro y hy
  exact (fiber_ncard_le S y hy).trans (le_max_right _ _)

/-- The same bound works in all algebraically closed extensions, not just all
fibers over one such field.  This is stronger than the fixed-field interface above. -/
theorem exists_uniform_fiber_bound_all_extensions
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k)) :
    ∃ B : ℕ, 1 ≤ B ∧
      ∀ (K : Type w) [Field K] [Algebra k K] [IsAlgClosed K] (y : ι → K),
        (fiber S y).Finite → (fiber S y).ncard ≤ B := by
  refine ⟨max 1 (finiteFiberBound S), le_max_left _ _, ?_⟩
  intro K _ _ _ y hy
  exact (fiber_ncard_le S y hy).trans (le_max_right _ _)

end UniformBound

section InfiniteSets

variable {K σ : Type*} [Field K] [Finite σ]

/-- Fixed unary data for the scalar image of one coordinate. -/
def coordinateLineData (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K)) (i : σ) :
    PrimeSpectrum.ConstructibleSetData (Polynomial K) :=
  unaryLineData (projection (fun _ : Unit => i) S)

/-- The same unary coordinate image data works in every algebraically closed extension. -/
theorem coordinateImage_points_eq_unaryPoints {Ω : Type*}
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K)) (i : σ) :
    coordinateImage (points S : Set (σ → Ω)) i =
      unaryPoints (coordinateLineData S i) (algebraMap K Ω) := by
  ext z
  rw [coordinateLineData, mem_unaryLineData, mem_projection_iff]
  constructor
  · rintro ⟨x, hx, hxi⟩
    refine ⟨x, hx, ?_⟩
    funext j
    exact hxi
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, congrFun h ()⟩

/-- An infinite constructible tuple set has a coordinate with cofinite scalar image. -/
theorem exists_cofinite_coordinate [IsAlgClosed K]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K))
    (hS : (points S : Set (σ → K)).Infinite) :
    ∃ i, (coordinateImage (points S : Set (σ → K)) i).Infinite ∧
      (coordinateImage (points S : Set (σ → K)) i)ᶜ.Finite := by
  obtain ⟨i, hi⟩ := exists_infinite_coordinateImage (points S) hS
  refine ⟨i, hi, ?_⟩
  have hd := unary_finite_or_cofinite (coordinateLineData S i) (algebraMap K K)
  rw [← coordinateImage_points_eq_unaryPoints S i] at hd
  exact hd.resolve_left hi

/-- Any value transcendental over `K` occurs in an infinite coordinate image in
any algebraically closed overfield.  The unary image data has not been recomputed
in that overfield. -/
theorem exists_point_of_transcendental_coordinate [IsAlgClosed K]
    {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K)) (i : σ)
    (hi : (coordinateImage (points S : Set (σ → K)) i).Infinite)
    (z : Ω) (hz : Transcendental K z) :
    ∃ x ∈ (points S : Set (σ → Ω)), x i = z := by
  have hi' : (unaryPoints (coordinateLineData S i) (RingHom.id K)).Infinite := by
    simpa only [coordinateImage_points_eq_unaryPoints, Algebra.algebraMap_self] using hi
  have hz' := transcendental_mem_unary (coordinateLineData S i) hi' z hz
  rw [← coordinateImage_points_eq_unaryPoints S i] at hz'
  exact hz'

/-- One coordinate of an infinite constructible set supports all prescribed
transcendental values, and has cofinite image already over the base field. -/
theorem infinite_coordinate_lifts [IsAlgClosed K]
    {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K))
    (hS : (points S : Set (σ → K)).Infinite) :
    ∃ i, (coordinateImage (points S : Set (σ → K)) i)ᶜ.Finite ∧
      ∀ z : Ω, Transcendental K z → ∃ x ∈ (points S : Set (σ → Ω)), x i = z := by
  obtain ⟨i, hi, hcof⟩ := exists_cofinite_coordinate S hS
  exact ⟨i, hcof, exists_point_of_transcendental_coordinate S i hi⟩

/-- Prescribe an entire independent family of coordinate values.  The resulting
solutions need not be disjoint; only their selected coordinates are prescribed. -/
theorem exists_samples_with_coordinates [IsAlgClosed K]
    {Ω τ : Type*} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K))
    (hS : (points S : Set (σ → K)).Infinite)
    (z : τ → Ω) (hz : AlgebraicIndependent K z) :
    ∃ (i : σ) (x : τ → σ → Ω),
      (∀ j, x j ∈ points S) ∧ (∀ j, x j i = z j) := by
  obtain ⟨i, hi⟩ := exists_infinite_coordinateImage (points S) hS
  have hw (j : τ) := exists_point_of_transcendental_coordinate S i hi (z j)
    (hz.transcendental j)
  choose x hx hxi using hw
  exact ⟨i, x, hx, hxi⟩

end InfiniteSets

section SampleField

variable (K : Type*) [Field K]

/-- A concrete algebraically closed overfield with `s` independent parameters.
Its universe is the same as that of `K`. -/
abbrev SampleField (s : ℕ) := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) K))

/-- The canonical independent parameters in `SampleField K s`. -/
def sampleParameters (s : ℕ) : Fin s → SampleField K s :=
  fun j => algebraMap (MvPolynomial (Fin s) K) (SampleField K s) (MvPolynomial.X j)

theorem sampleParameters_independent (s : ℕ) : AlgebraicIndependent K (sampleParameters K s) := by
  let P := MvPolynomial (Fin s) K
  let F := FractionRing P
  have hinj : Function.Injective (algebraMap P (SampleField K s)) := by
    rw [IsScalarTower.algebraMap_eq P F (SampleField K s)]
    exact (algebraMap F (SampleField K s)).injective.comp (IsFractionRing.injective P F)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) K).map'
    (f := IsScalarTower.toAlgHom K P (SampleField K s)) hinj

variable {K} {σ : Type*} [Finite σ] [IsAlgClosed K]

/-- An infinite constructible set supplies arbitrarily many algebraically
independent selected coordinates in an explicit algebraically closed overfield. -/
theorem exists_independent_samples
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial σ K))
    (hS : (points S : Set (σ → K)).Infinite) (s : ℕ) :
    ∃ (i : σ) (x : Fin s → σ → SampleField K s),
      (∀ j, x j ∈ points S) ∧ AlgebraicIndependent K (fun j => x j i) := by
  obtain ⟨i, x, hx, hxi⟩ := exists_samples_with_coordinates S hS
    (sampleParameters K s) (sampleParameters_independent K s)
  refine ⟨i, x, hx, ?_⟩
  have he : (fun j => x j i) = sampleParameters K s := funext hxi
  rw [he]
  exact sampleParameters_independent K s

end SampleField

section InfiniteFibers

variable {k K ι σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- The infinite-fiber form of the cofinite-coordinate and transcendental-value
lifting theorem, with the original parameters transported into the overfield. -/
theorem infinite_fiber_coordinate_lifts
    {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (hy : (fiber S y).Infinite) :
    ∃ i, (coordinateImage (fiber S y) i)ᶜ.Finite ∧
      ∀ z : Ω, Transcendental K z →
        ∃ x ∈ fiber S (algebraMap K Ω ∘ y), x i = z := by
  have hi : (points (fiberData S y) : Set (σ → K)).Infinite := by
    rwa [points_fiberData]
  obtain ⟨i, hcof, hlift⟩ := infinite_coordinate_lifts (Ω := Ω) (fiberData S y) hi
  refine ⟨i, ?_, ?_⟩
  · simpa only [points_fiberData] using hcof
  · intro z hz
    obtain ⟨x, hx, hxi⟩ := hlift z hz
    exact ⟨x, (mem_fiberData_iff S y x).mp hx, hxi⟩

/-- Independent-sample interface for a fiber in a given algebraically closed overfield. -/
theorem exists_fiber_samples_with_coordinates
    {Ω τ : Type*} [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [IsAlgClosed Ω]
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (hy : (fiber S y).Infinite)
    (z : τ → Ω) (hz : AlgebraicIndependent K z) :
    ∃ (i : σ) (x : τ → σ → Ω),
      (∀ j, x j ∈ fiber S (algebraMap K Ω ∘ y)) ∧ (∀ j, x j i = z j) := by
  have hi : (points (fiberData S y) : Set (σ → K)).Infinite := by
    rwa [points_fiberData]
  obtain ⟨i, x, hx, hxi⟩ := exists_samples_with_coordinates (fiberData S y) hi z hz
  exact ⟨i, x, fun j => (mem_fiberData_iff S y (x j)).mp (hx j), hxi⟩

/-- Arbitrarily many independent samples from an infinite fiber, without assuming
the existence of a transcendental overfield: `SampleField K s` explicitly supplies one. -/
theorem exists_independent_fiber_samples
    (S : PrimeSpectrum.ConstructibleSetData (MvPolynomial (ι ⊕ σ) k))
    (y : ι → K) (hy : (fiber S y).Infinite) (s : ℕ) :
    ∃ (i : σ) (x : Fin s → σ → SampleField K s),
      (∀ j, x j ∈ fiber S (algebraMap K (SampleField K s) ∘ y)) ∧
        AlgebraicIndependent K (fun j => x j i) := by
  obtain ⟨i, x, hx, hxi⟩ := exists_fiber_samples_with_coordinates S y hy
    (sampleParameters K s) (sampleParameters_independent K s)
  refine ⟨i, x, hx, ?_⟩
  have he : (fun j => x j i) = sampleParameters K s := funext hxi
  rw [he]
  exact sampleParameters_independent K s

end InfiniteFibers

end Erdos571Proof.Constructible
