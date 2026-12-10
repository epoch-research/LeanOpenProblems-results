import Submission.AlgebraicLower.ConstructibleLine

/-!
# Uniform finite geometric fibers and constructibility of infinitude

A coordinate projection is obtained by adding its graph equation and applying
Chevalley over `R[X]`.  The output is therefore fixed before specialization.
The line dichotomy bounds finite coordinate images; their Cartesian product
bounds the whole fiber.  Infinitude is a finite disjunction of the explicit
coefficient tests for the coordinate projections.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum Polynomial

variable {R K σ : Type*} [CommRing R] [Field K]

/-- Geometric points of a fixed polynomial constructible family at a ring map. -/
def GeometricPoints (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) :
    Set (σ → K) := {x | Holds D (MvPolynomial.eval₂Hom φ x)}

/-- Introduce a base variable `t` and the graph equation `x i - t = 0`. -/
def coordinateGraphPiece (B : BasicConstructibleSetData (MvPolynomial σ R)) (i : σ) :
    BasicConstructibleSetData (MvPolynomial σ R[X]) where
  f := MvPolynomial.map Polynomial.C B.f
  n := B.n + 1
  g := Fin.cons (MvPolynomial.X i - MvPolynomial.C Polynomial.X)
    (fun j ↦ MvPolynomial.map Polynomial.C (B.g j))

/-- The graph construction distributes over the finite disjunction. -/
def coordinateGraphData (D : ConstructibleSetData (MvPolynomial σ R)) (i : σ) :
    ConstructibleSetData (MvPolynomial σ R[X]) := D.image (fun B ↦ coordinateGraphPiece B i)

lemma coordinateGraphPiece_spec (B : BasicConstructibleSetData (MvPolynomial σ R))
    (φ : R →+* K) (i : σ) (t : K) (x : σ → K) :
    BasicHolds (coordinateGraphPiece B i)
      (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom φ t) x) ↔
      BasicHolds B (MvPolynomial.eval₂Hom φ x) ∧ x i = t := by
  have he : (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom φ t) x).comp
      (MvPolynomial.map Polynomial.C) = MvPolynomial.eval₂Hom φ x := by
    ext r <;> simp
  have he' (p : MvPolynomial σ R) :
      MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom φ t) x
        (MvPolynomial.map Polynomial.C p) = MvPolynomial.eval₂Hom φ x p :=
    DFunLike.congr_fun he p
  simp only [BasicHolds, coordinateGraphPiece, Fin.forall_fin_succ,
    Fin.cons_zero, Fin.cons_succ, map_sub, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, he', sub_eq_zero]
  tauto

lemma coordinateGraphData_spec (D : ConstructibleSetData (MvPolynomial σ R))
    (φ : R →+* K) (i : σ) (t : K) (x : σ → K) :
    Holds (coordinateGraphData D i)
      (MvPolynomial.eval₂Hom (Polynomial.eval₂RingHom φ t) x) ↔
      Holds D (MvPolynomial.eval₂Hom φ x) ∧ x i = t := by
  classical
  constructor
  · rintro ⟨A, hA, hx⟩
    obtain ⟨B, hBD, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hB, hi⟩ := (coordinateGraphPiece_spec B φ i t x).mp hx
    exact ⟨⟨B, hBD, hB⟩, hi⟩
  · rintro ⟨⟨B, hBD, hB⟩, hi⟩
    exact ⟨coordinateGraphPiece B i, Finset.mem_image.mpr ⟨B, hBD, rfl⟩,
      (coordinateGraphPiece_spec B φ i t x).mpr ⟨hB, hi⟩⟩

section Projection

variable [Finite σ]

/-- A fixed one-variable constructible description of the `i`th coordinate
projection, chosen over `R[X]`, not separately for each field or parameter. -/
def coordinateProjectionData (D : ConstructibleSetData (MvPolynomial σ R)) (i : σ) :
    ConstructibleSetData R[X] :=
  (exists_projection_data (coordinateGraphData D i)).choose

lemma coordinateProjectionData_toSet (D : ConstructibleSetData (MvPolynomial σ R)) (i : σ) :
    (coordinateProjectionData D i).toSet =
      PrimeSpectrum.comap MvPolynomial.C '' (coordinateGraphData D i).toSet :=
  (exists_projection_data (coordinateGraphData D i)).choose_spec

/-- The chosen spectral projection describes the actual coordinate image in
*every* algebraically closed specialization. -/
theorem coordinateProjection_spec [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) (i : σ) :
    LinePoints (coordinateProjectionData D i) φ =
      (fun x : σ → K ↦ x i) '' GeometricPoints D φ := by
  ext t
  change Holds (coordinateProjectionData D i) (Polynomial.eval₂RingHom φ t) ↔ _
  rw [projection_data_spec _ _ (coordinateProjectionData_toSet D i)]
  simp only [coordinateGraphData_spec, Set.mem_image, GeometricPoints, Set.mem_ofPred_eq]

omit [Field K] in
/-- A set in a finite Cartesian power is finite if every coordinate image is. -/
theorem finite_of_finite_coordinate_images (A : Set (σ → K))
    (h : ∀ i, ((fun x : σ → K ↦ x i) '' A).Finite) : A.Finite := by
  apply (Set.Finite.pi h).subset
  intro x hx i _
  exact ⟨x, hx, rfl⟩

omit [Field K] in
/-- Infinitude of a set in a finite Cartesian power is detected by one
coordinate image. -/
theorem infinite_iff_infinite_coordinate_image (A : Set (σ → K)) :
    A.Infinite ↔ ∃ i, ((fun x : σ → K ↦ x i) '' A).Infinite := by
  classical
  constructor
  · intro h
    by_contra! hf
    exact h (finite_of_finite_coordinate_images A hf)
  · rintro ⟨i, hi⟩ hA
    exact hi (hA.image _)

end Projection

section Bounds

variable [Fintype σ]

omit [Field K] in
/-- Cartesian-product bound for a set with finite coordinate images. -/
theorem ncard_le_prod_coordinate_images (A : Set (σ → K))
    (h : ∀ i, ((fun x : σ → K ↦ x i) '' A).Finite) :
    A.ncard ≤ ∏ i, ((fun x : σ → K ↦ x i) '' A).ncard := by
  let f : A → ∀ i, ((fun x : σ → K ↦ x i) '' A) :=
    fun x i ↦ ⟨x.1 i, ⟨x.1, x.2, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun he i)
  let : ∀ i, Finite ((fun x : σ → K ↦ x i) '' A) := fun i ↦ (h i).to_subtype
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_pi, Nat.card_coe_set_eq] using hc

/-- The product of the fixed one-coordinate bounds bounds every finite
geometric fiber. -/
def finiteFiberBound (D : ConstructibleSetData (MvPolynomial σ R)) : ℕ :=
  ∏ i, lineBound (coordinateProjectionData D i)

/-- **Uniform finite geometric fiber bound**, with no Bézout or Lang--Weil.
The bound depends only on the original finite data over `R`. -/
theorem finite_geometric_fiber_bound [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K)
    (h : (GeometricPoints D φ).Finite) :
    (GeometricPoints D φ).ncard ≤ finiteFiberBound D := by
  apply (ncard_le_prod_coordinate_images _ (fun i ↦ h.image _)).trans
  apply Finset.prod_le_prod (fun _ _ ↦ Nat.zero_le _)
  intro i _
  rw [← coordinateProjection_spec D φ i]
  apply finite_line_bound
  rw [coordinateProjection_spec]
  exact h.image _

/-- One fixed constant controlling both finite fibers and excluded sets of
cofinite coordinate projections. -/
def uniformFiberBound (D : ConstructibleSetData (MvPolynomial σ R)) : ℕ :=
  finiteFiberBound D + ∑ i, lineBound (coordinateProjectionData D i)

/-- Every geometric fiber is uniformly small or has a coordinate projection
missing only uniformly many elements of the algebraically closed field. -/
theorem geometric_fiber_finite_or_cofinite_projection [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) :
    ((GeometricPoints D φ).Finite ∧ (GeometricPoints D φ).ncard ≤ uniformFiberBound D) ∨
    ∃ i, ((fun x : σ → K ↦ x i) '' GeometricPoints D φ)ᶜ.Finite ∧
      ((fun x : σ → K ↦ x i) '' GeometricPoints D φ)ᶜ.ncard ≤ uniformFiberBound D := by
  classical
  by_cases hf : (GeometricPoints D φ).Finite
  · exact Or.inl ⟨hf, (finite_geometric_fiber_bound D φ hf).trans (Nat.le_add_right _ _)⟩
  · obtain ⟨i, hi⟩ := (infinite_iff_infinite_coordinate_image _).mp hf
    rw [← coordinateProjection_spec D φ i] at hi
    obtain ⟨hcof, hcard⟩ := line_cofinite_of_infiniteCondition _ φ
      ((line_infinite_iff _ φ).mp hi)
    refine Or.inr ⟨i, ?_, ?_⟩
    · rwa [coordinateProjection_spec] at hcof
    · rw [← coordinateProjection_spec D φ i]
      apply hcard.trans
      calc
        lineBound (coordinateProjectionData D i) ≤ ∑ j, lineBound (coordinateProjectionData D j) :=
          Finset.single_le_sum (f := fun j ↦ lineBound (coordinateProjectionData D j))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ uniformFiberBound D := Nat.le_add_left _ _

/-- Fixed constructible data defining infinitude of the entire geometric fiber. -/
def infiniteFiberData (D : ConstructibleSetData (MvPolynomial σ R)) : ConstructibleSetData R :=
  Finset.univ.biUnion (fun i ↦ infiniteLineData (coordinateProjectionData D i))

/-- **Constructibility of the infinite geometric fiber locus**, with one fixed
formula valid in every algebraically closed field and characteristic. -/
theorem infiniteFiberData_spec [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) :
    Holds (infiniteFiberData D) φ ↔ (GeometricPoints D φ).Infinite := by
  classical
  rw [infinite_iff_infinite_coordinate_image]
  constructor
  · rintro ⟨B, hB, hφ⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
    refine ⟨i, ?_⟩
    rw [← coordinateProjection_spec D φ i]
    exact (infiniteLineData_iff_infinite _ φ).mp ⟨B, hi, hφ⟩
  · rintro ⟨i, hi⟩
    rw [← coordinateProjection_spec D φ i] at hi
    obtain ⟨B, hB, hφ⟩ := (infiniteLineData_iff_infinite _ φ).mpr hi
    exact ⟨B, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hB⟩, hφ⟩

end Bounds

end Erdos571Lower
