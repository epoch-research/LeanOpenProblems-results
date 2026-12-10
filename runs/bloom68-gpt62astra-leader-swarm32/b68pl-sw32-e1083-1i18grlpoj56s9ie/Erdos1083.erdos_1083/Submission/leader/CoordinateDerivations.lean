import Submission.DifferentialRigidity

/-!
# Coordinate derivations for function fields in characteristic zero

Given a transcendence basis `xᵢ` of `F/k`, the differentials `dxᵢ` form a basis
of the Kähler differential module, including for a possibly infinite algebraic
extension of `k(x)`. The proof uses étale base change, first along the fraction
field of the polynomial ring, then along the separable field extension.
-/

namespace Erdos1083.CoordinateDerivations

open Module MvPolynomial

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F] [CharZero k]

/-- The Kähler differentials of a transcendence basis are a basis, in
characteristic zero. -/
theorem exists_basis {x : ι → F} (h : IsTranscendenceBasis k x) :
    ∃ b : Basis ι F Ω[F⁄k], ∀ i, b i = KaehlerDifferential.D k F (x i) := by
  let A := MvPolynomial ι k
  let B := IntermediateField.adjoin k (Set.range x)
  let e := h.1.aevalEquivField
  let : Algebra A B := (e.toRingHom.comp (algebraMap A (FractionRing A))).toAlgebra
  let eA : FractionRing A ≃ₐ[A] B := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl
  let : IsFractionRing A B := IsFractionRing.of_algEquiv eA
  let : Algebra A F := ((algebraMap B F).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B F := IsScalarTower.of_algebraMap_eq' rfl
  have heval (a : A) : algebraMap A F a = aeval x a := h.1.aevalEquivField_algebraMap_apply_coe a
  let : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq fun t => (heval (.C t)).trans (aeval_C x t) |>.symm
  let : Algebra.FormallyEtale A B := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let : Algebra.IsAlgebraic B F := h.isAlgebraic_field
  let : Algebra.FormallyEtale B F := Algebra.FormallyEtale.of_isSeparable B F
  let : Algebra.FormallyEtale A F := Algebra.FormallyEtale.comp A B F
  refine ⟨IsBaseChange.basis (KaehlerDifferential.mvPolynomialBasis k ι)
    (KaehlerDifferential.isBaseChange_of_formallyEtale k A F), fun i => ?_⟩
  rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D,
    heval, aeval_X]

/-- The basis with values `D xᵢ`. -/
noncomputable def basis {x : ι → F} (h : IsTranscendenceBasis k x) : Basis ι F Ω[F⁄k] :=
  (exists_basis h).choose

@[simp] theorem basis_apply {x : ι → F} (h : IsTranscendenceBasis k x) (i : ι) :
    basis h i = KaehlerDifferential.D k F (x i) := (exists_basis h).choose_spec i

/-- Derivation which takes `xⱼ` to `δᵢⱼ`. -/
noncomputable def coordDer {x : ι → F} (h : IsTranscendenceBasis k x) (i : ι) :
    Derivation k F F := ((basis h).coord i).compDer (KaehlerDifferential.D k F)

@[simp] theorem coordDer_apply_coord [DecidableEq ι] {x : ι → F}
    (h : IsTranscendenceBasis k x) (i j : ι) :
    coordDer h i (x j) = if i = j then 1 else 0 := by
  change (basis h).repr (KaehlerDifferential.D k F (x j)) i = _
  rw [← basis_apply h, Basis.repr_self_apply]
  by_cases he : i = j <;> simp [he, eq_comm]

/-- Derivations with the same coordinate values agree everywhere. -/
theorem ext {x : ι → F} (h : IsTranscendenceBasis k x) {M : Type*}
    [AddCommGroup M] [Module F M] [Module k M] [IsScalarTower k F M]
    (D₁ D₂ : Derivation k F M) (hh : ∀ i, D₁ (x i) = D₂ (x i)) : D₁ = D₂ := by
  have he : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    apply (basis h).ext
    intro i
    simpa using hh i
  rw [← D₁.liftKaehlerDifferential_comp, he, D₂.liftKaehlerDifferential_comp]

/-- Coordinate derivatives commute, even in the algebraic extension of the
rational function field. -/
theorem coordDer_comm {x : ι → F} (h : IsTranscendenceBasis k x) (i j : ι) (a : F) :
    coordDer h i (coordDer h j a) = coordDer h j (coordDer h i a) := by
  classical
  have he : ⁅coordDer h i, coordDer h j⁆ = 0 := by
    apply ext h
    intro v
    simp only [Derivation.commutator_apply, coordDer_apply_coord, Derivation.zero_apply]
    split <;> split <;> simp
  simpa [Derivation.commutator_apply, sub_eq_zero] using congrArg (fun D : Derivation k F F => D a) he

/-- If the differential of `a` vanishes then `a` is algebraic over the base.
Embed a hypothetical transcendental `a` in a fresh transcendence basis. -/
theorem isAlgebraic_of_D_eq_zero {a : F} (hzero : KaehlerDifferential.D k F a = 0) :
    IsAlgebraic k a := by
  by_contra ht
  have h : AlgebraicIndepOn k id ({a} : Set F) :=
    (algebraicIndependent_singleton_iff (⟨a, Set.mem_singleton a⟩ : ({a} : Set F))).2 ht
  obtain ⟨t, hat, htb⟩ := exists_isTranscendenceBasis_superset h
  let i : t := ⟨a, hat (Set.mem_singleton a)⟩
  exact (basis htb).ne_zero i ((basis_apply htb i).trans hzero)

/-- In an extension of an algebraically closed field, simultaneous constants
of the coordinate derivations are precisely the scalars. -/
theorem constants_iff [IsAlgClosed k] {x : ι → F} (h : IsTranscendenceBasis k x) (a : F) :
    (∀ i, coordDer h i a = 0) ↔ ∃ t : k, algebraMap k F t = a := by
  constructor
  · intro hz
    have hzero : KaehlerDifferential.D k F a = 0 := by
      apply (basis h).ext_elem
      intro i
      rw [map_zero, Finsupp.zero_apply]
      exact hz i
    have hm : a ∈ algebraicClosure k F := mem_algebraicClosure_iff.mpr (isAlgebraic_of_D_eq_zero hzero)
    rwa [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k F), IntermediateField.mem_bot] at hm
  · rintro ⟨t, rfl⟩ i
    exact (coordDer h i).map_algebraMap t

/-- Assign values freely on a transcendence basis and extend uniquely to a
`k`-derivation of `F`. -/
theorem existsUnique_derivation {x : ι → F} (h : IsTranscendenceBasis k x) (v : ι → F) :
    ∃! D : Derivation k F F, ∀ i, D (x i) = v i := by
  let D := ((basis h).constr F v).compDer (KaehlerDifferential.D k F)
  have hD (i : ι) : D (x i) = v i := by
    change (basis h).constr F v (KaehlerDifferential.D k F (x i)) = v i
    rw [← basis_apply h, Basis.constr_basis]
  exact ⟨D, hD, fun E hE => ext h E D fun i => (hE i).trans (hD i).symm⟩

/-- Maximal-null infinitesimal graph in hyperbolic coordinates, in a
function field: the affine equation has coefficients in `k`, not merely `F`.
`x` are the projected generic coordinates. -/
theorem affine_skew_over_base [IsAlgClosed k] [Fintype ι] {x Y : ι → F}
    (h : IsTranscendenceBasis k x) (hskew : ∀ i j, coordDer h i (Y j) + coordDer h j (Y i) = 0) :
    ∃ (U : Matrix ι ι k) (b : ι → k), (∀ i j, U i j + U j i = 0) ∧
      ∀ j, Y j = algebraMap k F (b j) + ∑ i, x i * algebraMap k F (U i j) := by
  classical
  have : CharZero F := Algebra.charZero_of_charZero k F
  obtain ⟨V, c, hV, hc, hvv, he⟩ := DifferentialRigidity.skewJacobian_affine (coordDer h)
    (coordDer_apply_coord h) (fun _ _ a => coordDer_comm h _ _ (Y a)) hskew
  choose U hU using (fun i j => (constants_iff h (V i j)).mp fun l => hV l i j)
  choose b hb using (fun j => (constants_iff h (c j)).mp fun l => hc l j)
  refine ⟨U, b, ?_, ?_⟩
  · intro i j
    apply (algebraMap k F).injective
    simpa only [map_add, hU, map_zero] using hvv i j
  · intro j
    simpa only [hb, hU] using he j

end Erdos1083.CoordinateDerivations
