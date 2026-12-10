import Submission.AlgebraicLower.ConstructibleCounting

/-!
# Generic transcendental points of infinite fibers

The explicit coefficient test for an infinite line fiber is equivalent to
membership of any element transcendental over the coefficient field.  In
particular `AlgebraicClosure (RatFunc K)` supplies a concrete extension in
which infinite geometric fibers acquire a transcendental coordinate.

This is the geometric input to a future transcendence-degree induction, not
an assertion that that induction or its incidence bounds have been completed.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum Polynomial

variable {R K L σ : Type*} [CommRing R] [Field K] [Field L] [Algebra K L]

/-- The coefficient infinitude test is equivalent to membership of an element
transcendental over the specialized coefficient field. -/
theorem infiniteBranch_iff_transcendental_mem
    (B : BasicConstructibleSetData R[X]) (φ : R →+* K)
    (t : L) (ht : Transcendental K t) :
    InfiniteBranch B φ ↔ t ∈ BasicLinePoints B ((algebraMap K L).comp φ) := by
  have he (p : R[X]) : Polynomial.eval₂RingHom ((algebraMap K L).comp φ) t p =
      Polynomial.aeval t (p.map φ) := (Polynomial.eval₂_map φ (algebraMap K L) t).symm
  constructor
  · rintro ⟨hg, hf⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [he, hg i, map_zero]
    · rw [he]
      exact fun h ↦ hf ((transcendental_iff.mp ht) _ h)
  · rintro ⟨hg, hf⟩
    refine ⟨fun i ↦ (transcendental_iff.mp ht) _ ?_, ?_⟩
    · rw [← he]
      exact hg i
    · intro h
      apply hf
      rw [he, h, map_zero]

/-- A fixed infinite-fiber formula is the exact generic-point membership test,
without any algebraic-closure assumption on the coefficient field. -/
theorem infiniteLineData_iff_transcendental_mem
    (D : ConstructibleSetData R[X]) (φ : R →+* K)
    (t : L) (ht : Transcendental K t) :
    Holds (infiniteLineData D) φ ↔ t ∈ LinePoints D ((algebraMap K L).comp φ) := by
  rw [infiniteLineData_spec]
  simp only [InfiniteLineCondition, LinePoints, Set.mem_ofPred_eq, Holds,
    infiniteBranch_iff_transcendental_mem (t := t) (ht := ht)]
  rfl

/-- A concrete algebraically closed extension containing a new transcendental. -/
abbrev GenericField (K : Type*) [Field K] := AlgebraicClosure (RatFunc K)

/-- The generic coordinate in `GenericField K`. -/
def genericElement (K : Type*) [Field K] : GenericField K :=
  algebraMap (RatFunc K) (GenericField K) RatFunc.X

/-- The generic coordinate is transcendental over the whole coefficient field. -/
theorem genericElement_transcendental (K : Type*) [Field K] :
    Transcendental K (genericElement K) :=
  (transcendental_algebraMap_iff (algebraMap (RatFunc K) (GenericField K)).injective).mpr
    RatFunc.transcendental_X

/-- The infinite-fiber locus guarantees an actual point with a new
transcendental coordinate in a specified algebraically closed extension.
This is valid even when the parameter field `K` itself is not closed. -/
theorem infiniteFiberData_has_generic_point [Fintype σ]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K)
    (h : Holds (infiniteFiberData D) φ) :
    ∃ x ∈ GeometricPoints D ((algebraMap K (GenericField K)).comp φ),
      ∃ i, x i = genericElement K := by
  classical
  obtain ⟨B, hB, hφ⟩ := h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hB
  have ht : genericElement K ∈ LinePoints (coordinateProjectionData D i)
      ((algebraMap K (GenericField K)).comp φ) :=
    (infiniteLineData_iff_transcendental_mem _ φ _ (genericElement_transcendental K)).mp
      ⟨B, hi, hφ⟩
  rw [coordinateProjection_spec] at ht
  obtain ⟨x, hx, he⟩ := ht
  exact ⟨x, hx, i, he⟩

/-- An infinite geometric fiber has a point with a coordinate transcendental
over the original algebraically closed field after passing to `GenericField`. -/
theorem infinite_geometric_fiber_has_generic_point [Fintype σ] [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K)
    (h : (GeometricPoints D φ).Infinite) :
    ∃ x ∈ GeometricPoints D ((algebraMap K (GenericField K)).comp φ),
      ∃ i, Transcendental K (x i) := by
  obtain ⟨x, hx, i, hi⟩ := infiniteFiberData_has_generic_point D φ
    ((infiniteFiberData_spec D φ).mpr h)
  exact ⟨x, hx, i, hi ▸ genericElement_transcendental K⟩

/-- A concrete zero-dimensionality test sufficient for the finite-fiber bound:
all points in `GenericField K` have coordinates algebraic over `K`. -/
theorem finite_geometric_fiber_of_algebraic_generic_points [Fintype σ] [IsAlgClosed K]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K)
    (h : ∀ x ∈ GeometricPoints D ((algebraMap K (GenericField K)).comp φ),
      ∀ i, IsAlgebraic K (x i)) :
    (GeometricPoints D φ).Finite ∧ (GeometricPoints D φ).ncard ≤ finiteFiberBound D := by
  have hf : (GeometricPoints D φ).Finite := by
    by_contra hi
    obtain ⟨x, hx, i, ht⟩ := infinite_geometric_fiber_has_generic_point D φ hi
    exact ht (h x hx i)
  exact ⟨hf, finite_geometric_fiber_bound D φ hf⟩

section Independence

variable {k ι : Type*} [CommRing k] [Algebra k K]

/-- The new generic element extends any algebraically independent tuple in
the coefficient field.  This avoids a hidden dimension or generic-fiber axiom. -/
theorem genericElement_independent_with (a : ι → K) (ha : AlgebraicIndependent k a) :
    AlgebraicIndependent k
      (Sum.elim (fun _ : Unit ↦ genericElement K) (algebraMap K (GenericField K) ∘ a)) :=
  ha.sumElim_comp
    (algebraicIndependent_unique_type_iff.mpr (genericElement_transcendental K))

/-- Concrete independence-growth interface for later transcendence-degree
arguments: over an infinite fiber, one can append an independent fiber
coordinate to any independent tuple already in the parameter field. -/
theorem infiniteFiberData_has_independent_point [Fintype σ]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K)
    (h : Holds (infiniteFiberData D) φ) (a : ι → K) (ha : AlgebraicIndependent k a) :
    ∃ x ∈ GeometricPoints D ((algebraMap K (GenericField K)).comp φ),
      ∃ i, AlgebraicIndependent k
        (Sum.elim (fun _ : Unit ↦ x i) (algebraMap K (GenericField K) ∘ a)) := by
  obtain ⟨x, hx, i, hi⟩ := infiniteFiberData_has_generic_point D φ h
  refine ⟨x, hx, i, ?_⟩
  rw [hi]
  exact genericElement_independent_with a ha

end Independence


end Erdos571Lower
