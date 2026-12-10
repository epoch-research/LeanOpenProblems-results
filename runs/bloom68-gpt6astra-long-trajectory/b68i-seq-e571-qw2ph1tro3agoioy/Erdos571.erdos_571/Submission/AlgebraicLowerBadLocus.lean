import Submission.AlgebraicLowerDimension
import Submission.AlgebraicLowerUniform

/-!
# Constructibility and point counts for the positive-dimensional fibre locus

The bad locus is the image of the closed non-quasi-finite locus. Algebraic
Zariski's Main Theorem supplies openness on the source, and Chevalley supplies
constructibility on a Noetherian base. All primes, including primes whose
residue fields are transcendental over the ground field, are included.

This argument does not use the uniform finite-fibre bound over algebraic
extensions. No reducedness or geometric irreducibility assumption is needed.
-/

noncomputable section

open scoped TensorProduct
open Set Topology

namespace Erdos571.AlgebraicLower.BadLocus

universe u v

section Constructibility

variable (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]
  [Algebra.FiniteType B A]

/-- Algebraic Zariski's Main Theorem makes the quasi-finite locus open.
This is a statement about prime spectra, without passing through schemes. -/
theorem isOpen_quasiFiniteAt :
    IsOpen {q : PrimeSpectrum A | Algebra.QuasiFiniteAt B q.asIdeal} := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  let : Algebra.QuasiFiniteAt B q.asIdeal := hq
  obtain ⟨r, hrq, hr⟩ := Algebra.ZariskisMainProperty.of_finiteType (R := B) q.asIdeal
  refine ⟨PrimeSpectrum.basicOpen r.1, ?_, (PrimeSpectrum.basicOpen r.1).isOpen, hrq⟩
  intro q' hq'
  exact Algebra.ZariskisMainProperty.quasiFiniteAt q'.asIdeal ⟨r, hq', hr⟩

/-- A finite-type residue-field fibre is module-finite exactly when every
point of the spectral fibre is quasi-finite. Empty fibres are included. -/
theorem moduleFinite_fibre_iff (p : PrimeSpectrum B) :
    Module.Finite p.asIdeal.ResidueField (p.asIdeal.Fiber A) ↔
      ∀ q : PrimeSpectrum A, PrimeSpectrum.comap (algebraMap B A) q = p →
        Algebra.QuasiFiniteAt B q.asIdeal := by
  constructor
  · intro hp q hq
    subst p
    let : Module.Finite (q.comap (algebraMap B A)).asIdeal.ResidueField
        ((q.comap (algebraMap B A)).asIdeal.Fiber A) := hp
    let : IsArtinianRing ((q.comap (algebraMap B A)).asIdeal.Fiber A) :=
      .of_finite (q.comap (algebraMap B A)).asIdeal.ResidueField _
    let : DiscreteTopology
        (PrimeSpectrum.comap (algebraMap B A) ⁻¹' {q.comap (algebraMap B A)}) :=
      (PrimeSpectrum.preimageHomeomorphFiber B A (q.comap (algebraMap B A))).symm.discreteTopology
    exact Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber q (isOpen_discrete _)
  · intro h
    let e := PrimeSpectrum.preimageHomeomorphFiber B A p
    have hq (Q : PrimeSpectrum (p.asIdeal.Fiber A)) :
        Algebra.QuasiFiniteAt p.asIdeal.ResidueField Q.asIdeal := by
      let : Algebra.QuasiFiniteAt B (e.symm Q).1.asIdeal := h (e.symm Q).1 (e.symm Q).2
      exact Algebra.QuasiFiniteAt.baseChange (e.symm Q).1.asIdeal Q.asIdeal rfl
    let : DiscreteTopology (PrimeSpectrum (p.asIdeal.Fiber A)) :=
      discreteTopology_iff_isOpen_singleton.mpr fun Q => by
        let := hq Q
        exact (Algebra.QuasiFiniteAt.isClopen_singleton (R := p.asIdeal.ResidueField) Q).isOpen
    apply (Module.finite_iff_isArtinianRing p.asIdeal.ResidueField (p.asIdeal.Fiber A)).mpr
    exact isArtinianRing_iff_isNoetherianRing_krullDimLE_zero.mpr
      ⟨Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _,
        (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp inferInstance).2⟩

/-- The geometrically positive-dimensional fibre locus is exactly the image
of the non-quasi-finite locus, not just a subset of that image. -/
theorem badFibreLocus_eq_image :
    Dimension.badFibreLocus B A =
      PrimeSpectrum.comap (algebraMap B A) ''
        {q : PrimeSpectrum A | ¬ Algebra.QuasiFiniteAt B q.asIdeal} := by
  classical
  ext p
  change Algebra.Transcendental p.asIdeal.ResidueField (p.asIdeal.Fiber A) ↔ _
  rw [Dimension.transcendental_iff_not_moduleFinite, moduleFinite_fibre_iff B A p]
  simp only [not_forall, exists_prop, Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun q => and_comm

/-- Constructibility of the full bad-fibre locus over any Noetherian base.
In particular, no algebraicity hypothesis on residue fields is present. -/
theorem isConstructible_badFibreLocus [IsNoetherianRing B] :
    Topology.IsConstructible (Dimension.badFibreLocus B A) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  rw [badFibreLocus_eq_image B A]
  apply PrimeSpectrum.isConstructible_comap_image
    (RingHom.FinitePresentation.of_finiteType.mp (RingHom.finiteType_algebraMap.mpr inferInstance))
  exact ((TopologicalSpace.NoetherianSpace.isCompact _).isConstructible
    (isOpen_quasiFiniteAt B A)).compl

end Constructibility

section Codimension

variable (k B A : Type u) [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra B A] [Algebra.FiniteType k B] [Algebra.FiniteType B A]

/-- The full bad-locus codimension theorem, now with constructibility proved
rather than supplied as an extra hypothesis. -/
theorem codimension_badFibreLocus (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (Dimension.tensorPower B A s),
      Algebra.trdeg k ((Dimension.tensorPower B A s) ⧸ q) ≤ D) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal (Dimension.badFibreLocus B A)) ≤
      (D - s : ℕ) := by
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact Dimension.codimension_badFibreLocus k B A s D hD (isConstructible_badFibreLocus B A)

end Codimension

section FiniteCharts

variable (B : Type u) [CommRing B] {ι : Type u} (A : ι → Type u)
  [∀ i, CommRing (A i)] [∀ i, Algebra B (A i)] [∀ i, Algebra.FiniteType B (A i)]
  [Finite ι]

/-- A finite union of affine-chart bad loci is constructible. This includes
principal inequality charts presented using an inverse variable. -/
theorem isConstructible_finite_chart_badLocus [IsNoetherianRing B] :
    Topology.IsConstructible (⋃ i, Dimension.badFibreLocus B (A i)) :=
  .iUnion fun i => isConstructible_badFibreLocus B (A i)

/-- Unconditional codimension for a finite collection of affine charts.
Only the pure tensor power of each chart is needed. -/
theorem codimension_finite_chart_union (k : Type u) [Field k] [Algebra k B]
    [Algebra.FiniteType k B] (s D : ℕ)
    (hD : ∀ i, ∀ q ∈ minimalPrimes (Dimension.tensorPower B (A i) s),
      Algebra.trdeg k ((Dimension.tensorPower B (A i) s) ⧸ q) ≤ D) :
    Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal (⋃ i, Dimension.badFibreLocus B (A i))) ≤
      (D - s : ℕ) := by
  let : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  exact Dimension.codimension_finite_chart_union k B A s D hD
    (fun i => isConstructible_badFibreLocus B (A i))

end FiniteCharts

section FieldValuedFibres

variable (B A L : Type u) [CommRing B] [CommRing A] [Field L]
  [Algebra B A] [Algebra B L] [Algebra.FiniteType B A]

/-- Badness at the kernel of any field-valued point agrees with positive
transcendence degree of its actual base-changed fibre. The target field can
be an arbitrary extension of the residue field, not just an algebraic one. -/
theorem kernelPoint_mem_badFibreLocus_iff_transcendental :
    kernelPoint (algebraMap B L) ∈ Dimension.badFibreLocus B A ↔
      Algebra.Transcendental L (L ⊗[B] A) := by
  let p := kernelPoint (algebraMap B L)
  have hunit : p.asIdeal.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap B L) := by
    intro b hb
    exact isUnit_iff_ne_zero.mpr hb
  let φ := Ideal.ResidueField.lift p.asIdeal (algebraMap B L) le_rfl hunit
  let : Algebra p.asIdeal.ResidueField L := φ.toAlgebra
  let : IsScalarTower B p.asIdeal.ResidueField L :=
    IsScalarTower.of_algebraMap_eq' (by
      ext b
      exact (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap B L) le_rfl hunit b).symm)
  let e := Algebra.TensorProduct.cancelBaseChange B p.asIdeal.ResidueField L L A
  change Algebra.Transcendental p.asIdeal.ResidueField (p.asIdeal.Fiber A) ↔ _
  rw [← Dimension.transcendental_baseChange_iff (K := p.asIdeal.ResidueField) L,
    Algebra.transcendental_iff_not_isAlgebraic, Algebra.transcendental_iff_not_isAlgebraic,
    e.isAlgebraic_iff]

/-- Exact geometric interpretation over the algebraic closure of the field
in which the parameter point is valued. -/
theorem kernelPoint_mem_badFibreLocus_iff_geometric :
    kernelPoint (algebraMap B L) ∈ Dimension.badFibreLocus B A ↔
      0 < ringKrullDim (AlgebraicClosure L ⊗[L] (L ⊗[B] A)) := by
  rw [Dimension.geometric_ringKrullDim_pos_iff,
    kernelPoint_mem_badFibreLocus_iff_transcendental B A L]

end FieldValuedFibres

section LocusPoints

variable (k B : Type u) [Field k] [CommRing B] [Algebra k B]

/-- Field-valued parameter points whose kernel belongs to a specified
spectral locus. Points, rather than just maximal ideals, are counted. -/
def locusPoints (L : Type v) [Field L] [Algebra k L] (S : Set (PrimeSpectrum B)) :
    Set (B →ₐ[k] L) :=
  {g | kernelPoint g.toRingHom ∈ S}

/-- A point of a locus is a point of its affine closure. -/
def locusPointToQuotient (L : Type v) [Field L] [Algebra k L]
    (S : Set (PrimeSpectrum B)) (g : locusPoints k B L S) :
    (B ⧸ PrimeSpectrum.vanishingIdeal S) →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ g.1 fun b hb =>
    (PrimeSpectrum.mem_vanishingIdeal S b).mp hb (kernelPoint g.1.toRingHom) g.2

/-- Passing to the affine closure does not identify distinct field-valued
parameter points. -/
theorem locusPointToQuotient_injective (L : Type v) [Field L] [Algebra k L]
    (S : Set (PrimeSpectrum B)) :
    Function.Injective (locusPointToQuotient k B L S) := by
  intro g h he
  apply Subtype.ext
  ext b
  exact DFunLike.congr_fun he (Ideal.Quotient.mk (PrimeSpectrum.vanishingIdeal S) b)

/-- A transcendence-degree bound on an affine closure gives one uniform
finite-field bound on all the points of the locus. The locus itself need
not be closed or constructible. Empty closures are handled explicitly. -/
theorem exists_locusPoints_bound_of_trdeg_le [Algebra.FiniteType k B]
    (S : Set (PrimeSpectrum B)) (d : ℕ)
    (hd : Algebra.trdeg k (B ⧸ PrimeSpectrum.vanishingIdeal S) ≤ d) :
    ∃ c : ℕ, ∀ (L : Type v) [Field L] [Algebra k L] [Fintype L],
      Finite (locusPoints k B L S) ∧
        Nat.card (locusPoints k B L S) ≤ c * Fintype.card L ^ d := by
  by_cases hS : S = ∅
  · subst S
    refine ⟨0, ?_⟩
    intro L _ _ _
    constructor
    · change Finite (∅ : Set (B →ₐ[k] L))
      infer_instance
    · simp [locusPoints]
  · let : Nontrivial (B ⧸ PrimeSpectrum.vanishingIdeal S) :=
      Ideal.Quotient.nontrivial_iff.mpr (PrimeSpectrum.vanishingIdeal_eq_top_iff.not.mpr hS)
    obtain ⟨c, hc⟩ := exists_point_bound_of_trdeg_le k
      (B ⧸ PrimeSpectrum.vanishingIdeal S) d hd
    refine ⟨c, ?_⟩
    intro L _ _ _
    let : Finite ((B ⧸ PrimeSpectrum.vanishingIdeal S) →ₐ[k] L) := (hc L).1
    exact ⟨Finite.of_injective _ (locusPointToQuotient_injective k B L S),
      (Nat.card_le_card_of_injective _ (locusPointToQuotient_injective k B L S)).trans (hc L).2⟩

end LocusPoints

section BadParameterPoints

variable (k B A : Type u) [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra B A]

/-- The actual field-valued bad parameter points of an affine family. -/
def badParameterPoints (L : Type v) [Field L] [Algebra k L] : Set (B →ₐ[k] L) :=
  locusPoints k B L (Dimension.badFibreLocus B A)

/-- This point predicate is exactly positivity of geometric fibre dimension
at the given parameter map, using that map as the scalar action. -/
theorem mem_badParameterPoints_iff_geometric [Algebra.FiniteType B A]
    (L : Type u) [Field L] [Algebra k L] (g : B →ₐ[k] L) :
    g ∈ badParameterPoints k B A L ↔
      letI : Algebra B L := g.toRingHom.toAlgebra
      0 < ringKrullDim (AlgebraicClosure L ⊗[L] (L ⊗[B] A)) := by
  let : Algebra B L := g.toRingHom.toAlgebra
  exact kernelPoint_mem_badFibreLocus_iff_geometric B A L

/-- The unconditional bad-parameter count: a componentwise bound `D` on
the `s`-fold fibre product gives `c * q^(D-s)` bad parameter points over every
finite target field. The constant is chosen before the field. -/
theorem exists_badParameterPoints_bound [Algebra.FiniteType k B] [Algebra.FiniteType B A]
    (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (Dimension.tensorPower B A s),
      Algebra.trdeg k ((Dimension.tensorPower B A s) ⧸ q) ≤ D) :
    ∃ c : ℕ, ∀ (L : Type v) [Field L] [Algebra k L] [Fintype L],
      Finite (badParameterPoints k B A L) ∧
        Nat.card (badParameterPoints k B A L) ≤ c * Fintype.card L ^ (D - s) :=
  exists_locusPoints_bound_of_trdeg_le k B (Dimension.badFibreLocus B A) (D - s)
    (codimension_badFibreLocus k B A s D hD)

/-- The same count written directly with positive Krull dimension of the
geometric fibre. No auxiliary predicate or constructibility hypothesis is
required of the caller. -/
theorem exists_geometric_badParameterPoints_bound
    [Algebra.FiniteType k B] [Algebra.FiniteType B A] (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (Dimension.tensorPower B A s),
      Algebra.trdeg k ((Dimension.tensorPower B A s) ⧸ q) ≤ D) :
    ∃ c : ℕ, ∀ (L : Type u) [Field L] [Algebra k L] [Fintype L],
      Nat.card {g : B →ₐ[k] L |
        letI : Algebra B L := g.toRingHom.toAlgebra
        0 < ringKrullDim (AlgebraicClosure L ⊗[L] (L ⊗[B] A))} ≤
          c * Fintype.card L ^ (D - s) := by
  obtain ⟨c, hc⟩ := exists_badParameterPoints_bound k B A s D hD
  refine ⟨c, ?_⟩
  intro L _ _ _
  have heq : {g : B →ₐ[k] L |
      letI : Algebra B L := g.toRingHom.toAlgebra
      0 < ringKrullDim (AlgebraicClosure L ⊗[L] (L ⊗[B] A))} =
      badParameterPoints k B A L := by
    ext g
    exact (mem_badParameterPoints_iff_geometric k B A L g).symm
  rw [heq]
  exact (hc L).2

/-- The unsaturated boundary case: if `D < s` there are no bad parameters,
over any target field, and not just a bound with exponent zero. -/
theorem badParameterPoints_eq_empty_of_lt (s D : ℕ)
    (hD : Algebra.trdeg k (Dimension.tensorPower B A s) ≤ D) (hDs : D < s)
    (L : Type v) [Field L] [Algebra k L] :
    badParameterPoints k B A L = ∅ := by
  simp [badParameterPoints, locusPoints,
    Dimension.badFibreLocus_eq_empty_of_lt k B A s D hD hDs]

end BadParameterPoints

/-- Uniform bad-parameter count for a finite collection of affine charts.
Membership in the union means that at least one chart has a bad fibre. -/
theorem exists_finite_chart_badParameterPoints_bound
    (k B : Type u) [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {ι : Type u} [Finite ι] (A : ι → Type u) [∀ i, CommRing (A i)]
    [∀ i, Algebra B (A i)] [∀ i, Algebra.FiniteType B (A i)] (s D : ℕ)
    (hD : ∀ i, ∀ q ∈ minimalPrimes (Dimension.tensorPower B (A i) s),
      Algebra.trdeg k ((Dimension.tensorPower B (A i) s) ⧸ q) ≤ D) :
    ∃ c : ℕ, ∀ (L : Type v) [Field L] [Algebra k L] [Fintype L],
      Finite (locusPoints k B L (⋃ i, Dimension.badFibreLocus B (A i))) ∧
        Nat.card (locusPoints k B L (⋃ i, Dimension.badFibreLocus B (A i))) ≤
          c * Fintype.card L ^ (D - s) :=
  exists_locusPoints_bound_of_trdeg_le k B _ (D - s)
    (codimension_finite_chart_union B A k s D hD)

section PolynomialParameters

variable (k τ A : Type u) [Field k] [CommRing A] [Algebra (MvPolynomial τ k) A]

/-- Bad parameter tuples in affine parameter space. The index type `τ`
contains all parameter coordinates, including any coefficient and root blocks. -/
def badPolynomialParameters (L : Type v) [Field L] [Algebra k L] : Set (τ → L) :=
  {p | kernelPoint (MvPolynomial.aeval (R := k) p).toRingHom ∈
    Dimension.badFibreLocus (MvPolynomial τ k) A}

/-- Every bad parameter tuple satisfies the equations of the affine closure
of the spectral bad locus. -/
theorem badPolynomialParameters_subset_zeroLocus
    (L : Type v) [Field L] [Algebra k L] :
    badPolynomialParameters k τ A L ⊆ MvPolynomial.zeroLocus L
      (PrimeSpectrum.vanishingIdeal (Dimension.badFibreLocus (MvPolynomial τ k) A)) := by
  intro p hp f hf
  exact (PrimeSpectrum.mem_vanishingIdeal _ f).mp hf
    (kernelPoint (MvPolynomial.aeval (R := k) p).toRingHom) hp

/-- The fixed-variety point-count theorem applies to the bad-locus closure,
with the codimension exponent proved here, without a constructibility input. -/
theorem exists_badClosure_zeroLocus_bound [Finite τ]
    [Algebra.FiniteType (MvPolynomial τ k) A] (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (Dimension.tensorPower (MvPolynomial τ k) A s),
      Algebra.trdeg k ((Dimension.tensorPower (MvPolynomial τ k) A s) ⧸ q) ≤ D) :
    ∃ c : ℕ, ∀ (L : Type v) [Field L] [Algebra k L] [Fintype L],
      Nat.card (MvPolynomial.zeroLocus L
        (PrimeSpectrum.vanishingIdeal (Dimension.badFibreLocus (MvPolynomial τ k) A))) ≤
          c * Fintype.card L ^ (D - s) :=
  exists_zeroLocus_point_bound _ (D - s)
    (codimension_badFibreLocus k (MvPolynomial τ k) A s D hD)

/-- Concrete tuple-count interface: at most `c * q^(D-s)` bad parameter
assignments, uniformly over finite fields carrying a `k`-algebra structure. -/
theorem exists_badPolynomialParameters_bound [Finite τ]
    [Algebra.FiniteType (MvPolynomial τ k) A] (s D : ℕ)
    (hD : ∀ q ∈ minimalPrimes (Dimension.tensorPower (MvPolynomial τ k) A s),
      Algebra.trdeg k ((Dimension.tensorPower (MvPolynomial τ k) A s) ⧸ q) ≤ D) :
    ∃ c : ℕ, ∀ (L : Type v) [Field L] [Algebra k L] [Fintype L],
      Nat.card (badPolynomialParameters k τ A L) ≤ c * Fintype.card L ^ (D - s) := by
  obtain ⟨c, hc⟩ := exists_badClosure_zeroLocus_bound k τ A s D hD
  refine ⟨c, ?_⟩
  intro L _ _ _
  exact (Set.ncard_le_ncard (badPolynomialParameters_subset_zeroLocus k τ A L)).trans (hc L)

end PolynomialParameters

end Erdos571.AlgebraicLower.BadLocus
