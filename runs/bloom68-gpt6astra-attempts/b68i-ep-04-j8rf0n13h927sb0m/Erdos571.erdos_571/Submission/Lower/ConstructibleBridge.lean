import Submission.Lower.Constructible

/-!
# The spectrum / geometric-point bridge

The non-maximal parameter kernels are important: a transcendental parameter tuple does not
give a closed point of the universal integer spectrum.  We amalgamate two fields with the
same kernel over the parameter ring, using a nonzero tensor product over that ring modulo
the common kernel.  Nullstellensatz then descends each basic polynomial condition from
this common extension to the prescribed algebraically closed field.
-/

noncomputable section

namespace Erdos571LowerAudit

open MvPolynomial PrimeSpectrum
open scoped TensorProduct

universe u v w

/-- Two field-valued points of a ring with the same kernel have a common field extension.
The nontriviality assertion is the field-base-change step in the geometric witness bridge. -/
theorem exists_field_amalgamation {R : Type u} {K : Type v} {L : Type w}
    [CommRing R] [Field K] [Field L] (f : R →+* K) (g : R →+* L)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ (Ω : Type (max v w)) (_ : Field Ω) (i : K →+* Ω) (j : L →+* Ω),
      i.comp f = j.comp g := by
  let Q := R ⧸ RingHom.ker f
  let fk : Q →+* K := f.kerLift
  let gl : Q →+* L := Ideal.Quotient.lift _ g (fun a ha => by
    exact (show a ∈ RingHom.ker g from h ▸ ha))
  let : Algebra Q K := fk.toAlgebra
  let : Algebra Q L := gl.toAlgebra
  have hfk : Function.Injective (algebraMap Q K) := f.kerLift_injective
  have hgl : Function.Injective (algebraMap Q L) :=
    RingHom.lift_injective_of_ker_le_ideal _ _ h.ge
  let T := K ⊗[Q] L
  let : Nontrivial T :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain Q K L hfk hgl
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let : m.IsMaximal := hm
  let : Field (T ⧸ m) := Ideal.Quotient.field m
  refine ⟨T ⧸ m, inferInstance,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeLeftRingHom,
    (Ideal.Quotient.mk m).comp Algebra.TensorProduct.includeRight.toRingHom, ?_⟩
  ext r
  change Ideal.Quotient.mk m (f r ⊗ₜ[Q] (1 : L)) =
    Ideal.Quotient.mk m ((1 : K) ⊗ₜ[Q] g r)
  exact congrArg (Ideal.Quotient.mk m)
    (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := Q) (A := K) (B := L)
      (Ideal.Quotient.mk _ r))

/-- A basic polynomial condition over an algebraically closed field descends from any
field extension. This is the strong Nullstellensatz, applied to the ideal of equalities. -/
theorem basic_condition_descends {K L σ : Type*} [Field K] [IsAlgClosed K] [Field L]
    [Algebra K L] [Finite σ] (B : BasicPolynomialCondition K σ) (x : σ → L)
    (hx : B.Holds (algebraMap K L) x) :
    ∃ y : σ → K, B.Holds (RingHom.id K) y := by
  classical
  by_contra hn
  let I : Ideal (MvPolynomial σ K) := Ideal.span (Set.range B.g)
  have hf : B.f ∈ MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) := by
    intro y hy
    have hg : ∀ i, eval₂ (RingHom.id K) y (B.g i) = 0 := fun i =>
      hy (B.g i) (Ideal.subset_span (Set.mem_range_self i))
    have : ¬ B.Holds (RingHom.id K) y := fun h => hn ⟨y, h⟩
    exact not_ne_iff.mp (fun h => this ⟨hg, h⟩)
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical] at hf
  have hI : I ≤ RingHom.ker (eval₂Hom (algebraMap K L) x) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hx.1 i
  have hrad := Ideal.radical_mono hI hf
  rw [Ideal.IsPrime.radical (RingHom.ker_isPrime _)] at hrad
  exact hx.2 hrad

/-- Specialization of the parameter variables, retaining the witness variables. -/
def specializeParameters {R K α β : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (t : α → K) :
    MvPolynomial (α ⊕ β) R →+* MvPolynomial β K :=
  eval₂Hom (MvPolynomial.C.comp φ) (Sum.elim (fun a => C (t a)) X)

@[simp] theorem eval_specializeParameters {R K L α β : Type*}
    [CommRing R] [CommRing K] [CommRing L]
    (φ : R →+* K) (ψ : K →+* L) (t : α → K) (z : β → L)
    (p : MvPolynomial (α ⊕ β) R) :
    eval₂ ψ z (specializeParameters φ t p) =
      eval₂ (ψ.comp φ) (Sum.elim (ψ ∘ t) z) p := by
  have h : (eval₂Hom ψ z).comp (specializeParameters φ t) =
      eval₂Hom (ψ.comp φ) (Sum.elim (ψ ∘ t) z) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [specializeParameters]
    · intro i; cases i <;> simp [specializeParameters]
  exact DFunLike.congr_fun h p

/-- Finitely many parameter and witness variables give a finitely presented projection. -/
theorem finitePresentation_rename_inl {R α β : Type*} [CommRing R]
    [Finite α] [Finite β] :
    (MvPolynomial.rename (Sum.inl : α → α ⊕ β) (R := R)).toRingHom.FinitePresentation := by
  let A := MvPolynomial α R
  let B := MvPolynomial (α ⊕ β) R
  let f : A →+* B := (MvPolynomial.rename Sum.inl).toRingHom
  let : Algebra A B := f.toAlgebra
  let : IsScalarTower R A B := .of_algebraMap_eq fun r => by
    change C r = MvPolynomial.rename Sum.inl (C r)
    simp
  let : Algebra.FinitePresentation A B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A B
  exact RingHom.finitePresentation_algebraMap.mpr inferInstance

/-- A basic piece above the evaluation kernel has a witness in the prescribed algebraically
closed field. No maximality hypothesis on the parameter kernel is imposed. -/
theorem basic_condition_witness {R K α β : Type*} [CommRing R] [Field K]
    [IsAlgClosed K] [Finite β] (φ : R →+* K) (t : α → K)
    (B : BasicPolynomialCondition R (α ⊕ β))
    (q : PrimeSpectrum (MvPolynomial (α ⊕ β) R)) (hq : q ∈ B.toSet)
    (hqt : PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom q = evaluationPrime φ t) :
    ∃ z : β → K, B.Holds φ (Sum.elim t z) := by
  let A := MvPolynomial (α ⊕ β) R
  let L := q.asIdeal.ResidueField
  let ρ : A →+* L := algebraMap A L
  let g : MvPolynomial α R →+* L := ρ.comp (MvPolynomial.rename Sum.inl).toRingHom
  have hker : RingHom.ker (eval₂Hom φ t) = RingHom.ker g := by
    change RingHom.ker (eval₂Hom φ t) = (RingHom.ker ρ).comap _
    rw [show RingHom.ker ρ = q.asIdeal from Ideal.ker_algebraMap_residueField _]
    exact (congrArg PrimeSpectrum.asIdeal hqt).symm
  obtain ⟨Ω, hΩ, i, j, hij⟩ := exists_field_amalgamation (eval₂Hom φ t) g hker
  let : Field Ω := hΩ
  let : Algebra K Ω := i.toAlgebra
  let z : β → Ω := fun b => j (ρ (X (Sum.inr b)))
  have heval : (eval₂Hom i z).comp (specializeParameters φ t) = j.comp ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h := DFunLike.congr_fun hij (C r)
      simpa [specializeParameters, g] using h
    · intro a
      cases a with
      | inl a =>
        have h := DFunLike.congr_fun hij (X a)
        simpa [specializeParameters, g] using h
      | inr b => simp [specializeParameters, z]
  have heval' (p : A) : eval₂ i z (specializeParameters φ t p) = j (ρ p) :=
    DFunLike.congr_fun heval p
  have hq' : (∀ a, B.g a ∈ q.asIdeal) ∧ B.f ∉ q.asIdeal := by
    simpa [BasicConstructibleSetData.toSet, PrimeSpectrum.mem_zeroLocus,
      Set.range_subset_iff] using hq
  have hz : BasicPolynomialCondition.Holds (B.map (specializeParameters φ t))
      (algebraMap K Ω) z := by
    constructor
    · intro a
      change eval₂ i z (specializeParameters φ t (B.g a)) = 0
      rw [heval', show ρ (B.g a) = 0 from
        Ideal.algebraMap_residueField_eq_zero.mpr (hq'.1 a), map_zero]
    · change eval₂ i z (specializeParameters φ t B.f) ≠ 0
      rw [heval', ne_eq, map_eq_zero_iff j j.injective]
      exact fun h => hq'.2 (Ideal.algebraMap_residueField_eq_zero.mp h)
  obtain ⟨y, hy⟩ := basic_condition_descends (B.map (specializeParameters φ t)) z hz
  refine ⟨y, ?_⟩
  simpa [BasicPolynomialCondition.Holds, BasicConstructibleSetData.map,
    eval_specializeParameters, Function.comp_def] using hy

/-- Spectrum-image membership is exactly existence of a geometric witness. The forward
implication uses nonzero base change and Nullstellensatz; it is valid for transcendental
parameter tuples as well as closed points. -/
theorem spectrum_image_iff_exists_witness {R K α β : Type*} [CommRing R] [Field K]
    [IsAlgClosed K] [Finite β] (S : PolynomialConstructible R (α ⊕ β))
    (φ : R →+* K) (t : α → K) :
    evaluationPrime φ t ∈ PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom '' S.toSet ↔
      ∃ z : β → K, S.Holds φ (Sum.elim t z) := by
  constructor
  · rintro ⟨q, hq, hqt⟩
    obtain ⟨B, hB, hqB⟩ : ∃ B ∈ S, q ∈ B.toSet := by
      simpa [ConstructibleSetData.toSet] using hq
    obtain ⟨z, hz⟩ := basic_condition_witness φ t B q hqB hqt
    exact ⟨z, B, hB, hz⟩
  · rintro ⟨z, hz⟩
    refine ⟨evaluationPrime φ (Sum.elim t z),
      (evaluationPrime_mem_constructible _ _ _).mpr hz, ?_⟩
    simp only [comap_evaluationPrime_rename, Function.comp_def, Sum.elim_inl]

namespace PolynomialConstructible

variable {R α β : Type*} [CommRing R] [Finite α] [Finite β]

/-- Chevalley applied once over the coefficient ring, before choosing a field or parameters. -/
theorem exists_projection (S : PolynomialConstructible R (α ⊕ β)) :
    ∃ T : PolynomialConstructible R α,
      T.toSet = PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom '' S.toSet := by
  exact exists_constructibleSetData_iff.mpr
    (isConstructible_comap_image finitePresentation_rename_inl S.isConstructible_toSet)

/-- One fixed polynomial description of the projected family. -/
def projection (S : PolynomialConstructible R (α ⊕ β)) : PolynomialConstructible R α :=
  (exists_projection S).choose

theorem projection_toSet (S : PolynomialConstructible R (α ⊕ β)) :
    S.projection.toSet = PrimeSpectrum.comap (MvPolynomial.rename Sum.inl).toRingHom '' S.toSet :=
  (exists_projection S).choose_spec

/-- Point-set Chevalley: the *same* fixed polynomial description works in every
algebraically closed field, in any characteristic, with any coefficient homomorphism. -/
@[simp] theorem holds_projection {K : Type*} [Field K] [IsAlgClosed K]
    (S : PolynomialConstructible R (α ⊕ β)) (φ : R →+* K) (t : α → K) :
    S.projection.Holds φ t ↔ ∃ z : β → K, S.Holds φ (Sum.elim t z) := by
  rw [← evaluationPrime_mem_constructible, projection_toSet,
    spectrum_image_iff_exists_witness]

/-- Actual witnesses imply projected membership even over a field which is not
algebraically closed. This is the direction needed when overcounting prime-field points. -/
theorem holds_projection_of_witness {K : Type*} [Field K]
    (S : PolynomialConstructible R (α ⊕ β)) (φ : R →+* K) (t : α → K) (z : β → K)
    (hz : S.Holds φ (Sum.elim t z)) : S.projection.Holds φ t := by
  rw [← evaluationPrime_mem_constructible, projection_toSet]
  refine ⟨evaluationPrime φ (Sum.elim t z),
    (evaluationPrime_mem_constructible _ _ _).mpr hz, ?_⟩
  simp only [comap_evaluationPrime_rename, Function.comp_def, Sum.elim_inl]

end PolynomialConstructible

end Erdos571LowerAudit
