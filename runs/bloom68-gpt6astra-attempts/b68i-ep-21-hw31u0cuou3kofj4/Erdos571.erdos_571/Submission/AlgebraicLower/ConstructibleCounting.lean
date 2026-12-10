import Submission.AlgebraicLower.ConstructibleFiber

/-!
# Field-extension compatibility and the finite-field counting step

This file provides the counting step needed for induction on the number of
variables.  It does **not** assert the transcendence-degree drop on the
infinite-fiber locus.  That geometric input must be supplied separately.
-/

noncomputable section

namespace Erdos571Lower

open PrimeSpectrum Polynomial

variable {R K L σ : Type*} [CommRing R] [Field K] [Field L]

/-- Quantifier-free constructible truth is unchanged by extension of fields. -/
@[simp] theorem basicHolds_fieldHom (B : BasicConstructibleSetData R)
    (φ : R →+* K) (ι : K →+* L) : BasicHolds B (ι.comp φ) ↔ BasicHolds B φ := by
  simp only [BasicHolds, RingHom.comp_apply, ne_eq, map_eq_zero]

@[simp] theorem holds_fieldHom (D : ConstructibleSetData R)
    (φ : R →+* K) (ι : K →+* L) : Holds D (ι.comp φ) ↔ Holds D φ := by
  simp only [Holds, basicHolds_fieldHom]

/-- Extending coordinates commutes with evaluation and preserves all equations
and inequations. -/
theorem geometricPoints_fieldHom (D : ConstructibleSetData (MvPolynomial σ R))
    (φ : R →+* K) (ι : K →+* L) (x : σ → K) :
    (fun i ↦ ι (x i)) ∈ GeometricPoints D (ι.comp φ) ↔ x ∈ GeometricPoints D φ := by
  have he : MvPolynomial.eval₂Hom (ι.comp φ) (fun i ↦ ι (x i)) =
      ι.comp (MvPolynomial.eval₂Hom φ x) := by
    ext r <;> simp
  change Holds D _ ↔ Holds D _
  rw [he, holds_fieldHom]

/-- A rational fiber injects into its geometric fiber.  Hence the uniform
geometric bound also bounds its rational points, with no lower point estimate. -/
theorem rational_fiber_bound [Fintype σ] [IsAlgClosed L]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) (ι : K →+* L)
    (h : (GeometricPoints D (ι.comp φ)).Finite) :
    (GeometricPoints D φ).Finite ∧ (GeometricPoints D φ).ncard ≤ finiteFiberBound D := by
  let f : (σ → K) → (σ → L) := fun x i ↦ ι (x i)
  have hf : Function.Injective f := by
    intro x y he
    funext i
    exact ι.injective (congrFun he i)
  have hs : f '' GeometricPoints D φ ⊆ GeometricPoints D (ι.comp φ) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (geometricPoints_fieldHom D φ ι x).mpr hx
  refine ⟨(h.subset hs).of_finite_image hf.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ hf]
  exact (Set.ncard_le_ncard hs h).trans (finite_geometric_fiber_bound D (ι.comp φ) h)

/-- Infinitude of the geometric fiber is unchanged by an extension between
algebraically closed fields, because its fixed defining data is quantifier-free. -/
theorem infinite_geometric_fiber_fieldHom [Fintype σ] [IsAlgClosed K] [IsAlgClosed L]
    (D : ConstructibleSetData (MvPolynomial σ R)) (φ : R →+* K) (ι : K →+* L) :
    (GeometricPoints D (ι.comp φ)).Infinite ↔ (GeometricPoints D φ).Infinite := by
  rw [← infiniteFiberData_spec, ← infiniteFiberData_spec, holds_fieldHom]

/-! ## Fixed constructible domain of a one-variable projection -/

/-- View an ordinary polynomial formula as a one-variable multivariate formula. -/
def lineAsMvData (D : ConstructibleSetData R[X]) :
    ConstructibleSetData (MvPolynomial Unit R) :=
  D.map (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingHom

/-- Fixed constructible data for the domain of a line family. -/
def lineProjectionData (D : ConstructibleSetData R[X]) : ConstructibleSetData R :=
  (exists_projection_data (lineAsMvData D)).choose

lemma lineProjectionData_toSet (D : ConstructibleSetData R[X]) :
    (lineProjectionData D).toSet =
      PrimeSpectrum.comap MvPolynomial.C '' (lineAsMvData D).toSet :=
  (exists_projection_data (lineAsMvData D)).choose_spec

lemma lineAsMvData_spec (D : ConstructibleSetData R[X]) (φ : R →+* K) (x : Unit → K) :
    Holds (lineAsMvData D) (MvPolynomial.eval₂Hom φ x) ↔
      x () ∈ LinePoints D φ := by
  rw [lineAsMvData, holds_map]
  have he : (MvPolynomial.eval₂Hom φ x).comp
      (MvPolynomial.uniqueAlgEquiv R Unit).symm.toRingHom =
      Polynomial.eval₂RingHom φ (x ()) := by
    apply RingHom.ext
    intro p
    exact MvPolynomial.eval₂_uniqueAlgEquiv_symm
  rw [he]
  rfl

/-- Full geometric semantics for the fixed projected domain. -/
theorem lineProjectionData_spec [IsAlgClosed K] (D : ConstructibleSetData R[X]) (φ : R →+* K) :
    Holds (lineProjectionData D) φ ↔ (LinePoints D φ).Nonempty := by
  rw [projection_data_spec _ _ (lineProjectionData_toSet D)]
  simp only [lineAsMvData_spec]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x (), hx⟩, fun ⟨t, ht⟩ ↦ ⟨fun _ ↦ t, ht⟩⟩

/-- Even over a nonclosed field, every rational point lies over the fixed
constructible projected domain.  The converse is deliberately not asserted. -/
theorem lineProjectionData_of_mem (D : ConstructibleSetData R[X]) (φ : R →+* K)
    {t : K} (ht : t ∈ LinePoints D φ) : Holds (lineProjectionData D) φ := by
  rw [← kernelPoint_mem, lineProjectionData_toSet]
  let x : Unit → K := fun _ ↦ t
  refine ⟨kernelPoint (MvPolynomial.eval₂Hom φ x), ?_, ?_⟩
  · exact (kernelPoint_mem _ _).mpr ((lineAsMvData_spec D φ x).mpr ht)
  · rw [comap_kernelPoint]
    congr 1
    ext r
    simp

/-! ## The counting step; no dimension assertion is hidden in its hypotheses -/

section FiniteCounting

variable {A : Type*} [Fintype A] [Fintype K]

/-- A family of line fibers indexed by a finite type. -/
def LineFamilyPoints (D : ConstructibleSetData R[X]) (ψ : A → R →+* K) : Set (A × K) :=
  {p | p.2 ∈ LinePoints D (ψ p.1)}

omit [Field K] in
/-- Count a finite family by summing the cardinalities of its fibers. -/
theorem ncard_line_family (S : A → Set K) :
    {p : A × K | p.2 ∈ S p.1}.ncard = ∑ a, (S a).ncard := by
  let e : {p : A × K | p.2 ∈ S p.1} ≃ Σ a, S a :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
      invFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  simpa only [Nat.card_sigma, Nat.card_coe_set_eq] using Nat.card_congr e

/-- Split the count into uniformly bounded finite fibers and arbitrary fibers
over the explicitly constructible infinite-fiber test.  `U` can be any upper
bound on the projected domain, notably `lineProjectionData D`.

The next geometric induction must bound `U` by `O(q^d)` and the infinite-fiber
test by `O(q^(d-1))`.  This lemma supplies precisely the arithmetic step. -/
theorem lineFamily_count_le (D : ConstructibleSetData R[X]) (ψ : A → R →+* K)
    (U : Set A) (hU : ∀ a t, t ∈ LinePoints D (ψ a) → a ∈ U) :
    (LineFamilyPoints D ψ).ncard ≤ lineBound D * U.ncard +
      Nat.card K * {a | Holds (infiniteLineData D) (ψ a)}.ncard := by
  classical
  change {p : A × K | p.2 ∈ LinePoints D (ψ p.1)}.ncard ≤ _
  rw [ncard_line_family (fun a ↦ LinePoints D (ψ a))]
  have hb (a : A) : (LinePoints D (ψ a)).ncard ≤
      lineBound D * (if a ∈ U then 1 else 0) +
      Nat.card K * (if Holds (infiniteLineData D) (ψ a) then 1 else 0) := by
    by_cases hi : Holds (infiniteLineData D) (ψ a)
    · have hcard := Set.ncard_le_card (LinePoints D (ψ a))
      simp only [hi, ↓reduceIte, mul_one]
      omega
    · have hcard := (line_finite_of_not_infiniteCondition D (ψ a)
        (fun h ↦ hi ((infiniteLineData_spec D (ψ a)).mpr h))).2
      by_cases ha : a ∈ U
      · simpa [hi, ha] using hcard
      · have he : LinePoints D (ψ a) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          exact fun t ht ↦ ha (hU a t ht)
        simp [he, hi, ha]
  calc
    _ ≤ ∑ a, (lineBound D * (if a ∈ U then 1 else 0) +
        Nat.card K * (if Holds (infiniteLineData D) (ψ a) then 1 else 0)) :=
      Finset.sum_le_sum (fun a _ ↦ hb a)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have heU : (Finset.univ.filter (fun a : A ↦ a ∈ U)) = U.toFinset := by
        ext a
        simp
      simp only [Finset.sum_boole, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, heU, Nat.cast_id]

/-- The count bound with both loci supplied as fixed constructible formulas. -/
theorem lineFamily_count_le_constructible (D : ConstructibleSetData R[X]) (ψ : A → R →+* K) :
    (LineFamilyPoints D ψ).ncard ≤
      lineBound D * {a | Holds (lineProjectionData D) (ψ a)}.ncard +
      Nat.card K * {a | Holds (infiniteLineData D) (ψ a)}.ncard :=
  lineFamily_count_le D ψ _ (fun a _ ht ↦ lineProjectionData_of_mem D (ψ a) ht)

/-- Numerical induction interface for positive dimension.  A domain bound in
exponent `d+1` and an infinite-fiber-locus bound in exponent `d` produce the
required exponent `d+1` for the total family. -/
theorem lineFamily_count_le_pow (D : ConstructibleSetData R[X]) (ψ : A → R →+* K)
    (d cdom cinf : ℕ)
    (hdom : {a | Holds (lineProjectionData D) (ψ a)}.ncard ≤ cdom * Nat.card K ^ (d + 1))
    (hinf : {a | Holds (infiniteLineData D) (ψ a)}.ncard ≤ cinf * Nat.card K ^ d) :
    (LineFamilyPoints D ψ).ncard ≤ (lineBound D * cdom + cinf) * Nat.card K ^ (d + 1) := by
  calc
    _ ≤ lineBound D * {a | Holds (lineProjectionData D) (ψ a)}.ncard +
        Nat.card K * {a | Holds (infiniteLineData D) (ψ a)}.ncard :=
      lineFamily_count_le_constructible D ψ
    _ ≤ lineBound D * (cdom * Nat.card K ^ (d + 1)) +
        Nat.card K * (cinf * Nat.card K ^ d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hdom) (Nat.mul_le_mul_left _ hinf)
    _ = _ := by rw [pow_succ]; ring

end FiniteCounting

end Erdos571Lower
