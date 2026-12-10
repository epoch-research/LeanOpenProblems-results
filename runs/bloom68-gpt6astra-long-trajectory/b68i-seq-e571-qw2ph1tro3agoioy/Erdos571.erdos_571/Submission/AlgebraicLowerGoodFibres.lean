import Submission.AlgebraicLowerIncidence
import Submission.AlgebraicLowerUniform

/-!
# Uniformly bounded rooted copies outside the incidence bad locus

The constant is chosen for the fixed incidence families, before the extension field,
all polynomial coefficients, and all root coordinates. Good parameters have finite
geometric chart fibres: their residue-field algebras are finite type and algebraic,
hence finite modules. We count every proper coloring and every collision-free chart.
No dimension estimate or balancedness hypothesis is needed for this implication.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Erdos571.AlgebraicLower.GoodFibres

open scoped TensorProduct

section PointFibres

variable {k B A L : Type*} [CommRing k] [CommRing B] [CommRing A] [CommRing L]
  [Algebra k B] [Algebra k A] [Algebra k L]

/-- Lifts of a specified parameter point to a fixed affine algebra family. -/
abbrev PointFibre (b : B →ₐ[k] A) (g : B →ₐ[k] L) :=
  {f : A →ₐ[k] L // f.comp b = g}

/-- Base change of the ground field preserves the actual point fibre. Both the
parameter ring and total algebra are base changed, so no parameter is fixed early. -/
def pointFibreBaseChangeEquiv (b : B →ₐ[k] A) (g : B →ₐ[k] L) :
    PointFibre b g ≃
      PointFibre (Algebra.TensorProduct.map (AlgHom.id L L) b)
        ((AlgHom.liftEquiv k L B L) g) :=
  Equiv.subtypeEquiv (AlgHom.liftEquiv k L A L) fun f => by
    constructor
    · intro hf
      apply Algebra.TensorProduct.ext_ring
      ext a
      simpa using DFunLike.congr_fun hf a
    · intro hf
      ext a
      simpa using DFunLike.congr_fun hf (1 ⊗ₜ[k] a)

/-- Point fibres commute with an isomorphism of target extension fields. -/
def pointFibreTargetEquiv {M : Type*} [CommRing M] [Algebra k M]
    (b : B →ₐ[k] A) (g : B →ₐ[k] L) (e : L ≃ₐ[k] M) :
    PointFibre b g ≃ PointFibre b (e.toAlgHom.comp g) :=
  Equiv.subtypeEquiv (AlgEquiv.arrowCongr (AlgEquiv.refl : A ≃ₐ[k] A) e) fun f => by
    constructor
    · intro hf
      ext a
      exact congrArg e (DFunLike.congr_fun hf a)
    · intro hf
      ext a
      exact e.injective (DFunLike.congr_fun hf a)

/-- The relative-algebra and restriction-fibre descriptions are identical, including
when the parameter map has a nonzero kernel. -/
def relativeHomEquivPointFibre [Algebra B A] [Algebra B L]
    [IsScalarTower k B A] [IsScalarTower k B L] :
    (A →ₐ[B] L) ≃ PointFibre (IsScalarTower.toAlgHom k B A)
      (IsScalarTower.toAlgHom k B L) where
  toFun f := ⟨f.restrictScalars k, by ext a; exact f.commutes a⟩
  invFun f :=
    { toRingHom := f.1.toRingHom
      commutes' := fun a => DFunLike.congr_fun f.2 a }
  left_inv _ := rfl
  right_inv _ := rfl

end PointFibres

section UniformFamilies

variable {k B A : Type*} [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A] [Algebra.FiniteType k B] [Algebra.FiniteType k A]

/-- Extend the fixed-field theorem from `Uniform` to an arbitrary fixed finite-type
algebra family, uniformly over every algebraic closure of the ground field. -/
theorem exists_uniform_finite_pointFibre_bound_algebraicClosure (b : B →ₐ[k] A) :
    ∃ M : ℕ, ∀ (L : Type*) [Field L] [Algebra k L] [IsAlgClosure k L]
      (g : B →ₐ[k] L), Finite (PointFibre b g) → Nat.card (PointFibre b g) ≤ M := by
  let Ω := AlgebraicClosure k
  let bΩ : (Ω ⊗[k] B) →ₐ[Ω] (Ω ⊗[k] A) :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) b
  let : IsNoetherianRing (Ω ⊗[k] B) := Algebra.FiniteType.isNoetherianRing Ω _
  obtain ⟨M, hM⟩ := exists_uniform_finite_restrict_fibre_bound bΩ
  have hΩ (g : B →ₐ[k] Ω) (hfin : Finite (PointFibre b g)) :
      Nat.card (PointFibre b g) ≤ M := by
    let := hfin
    let e := pointFibreBaseChangeEquiv b g
    have hf := Finite.of_equiv _ e
    rw [Nat.card_congr e]
    exact hM _ hf
  refine ⟨M, ?_⟩
  intro L _ _ _ g hfin
  let := hfin
  let e := pointFibreTargetEquiv b g (IsAlgClosure.equiv k L Ω)
  have hf := Finite.of_equiv _ e
  rw [Nat.card_congr e]
  exact hΩ _ hf

/-- One fixed finite-type algebra family has a uniform bound on its finite
geometric point fibres over all algebraic extension fields. Rational points inject
into geometric points; mere finiteness of a finite field's rational fibre is not used. -/
theorem exists_uniform_finite_geometric_pointFibre_bound (b : B →ₐ[k] A) :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      (g : B →ₐ[k] K),
      Finite (PointFibre b ((IsScalarTower.toAlgHom k K (AlgebraicClosure K)).comp g)) →
        Nat.card (PointFibre b ((IsScalarTower.toAlgHom k K (AlgebraicClosure K)).comp g)) ≤ M ∧
        Finite (PointFibre b g) ∧ Nat.card (PointFibre b g) ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_finite_pointFibre_bound_algebraicClosure b
  refine ⟨M, ?_⟩
  intro K _ _ _ g hfin
  let := hfin
  let e := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  let lift : PointFibre b g → PointFibre b (e.comp g) :=
    fun f => ⟨e.comp f.1, by rw [AlgHom.comp_assoc, f.2]⟩
  have hi : Function.Injective lift := by
    intro f h heq
    apply Subtype.ext
    ext a
    exact e.injective (DFunLike.congr_fun (congrArg Subtype.val heq) a)
  have hg := hM (AlgebraicClosure K) (e.comp g) hfin
  exact ⟨hg, Finite.of_injective lift hi, (Nat.card_le_card_of_injective lift hi).trans hg⟩

end UniformFamilies

universe u

section GoodAlgebras

variable (B A : Type u) [CommRing B] [CommRing A] [Algebra B A]
  [Algebra.FiniteType B A]

/-- A good residue-field fibre is a finite module, without reducedness or
nonemptiness assumptions and without any assumption on its residue field over
an earlier ground field. -/
theorem moduleFinite_fibre_of_not_bad (p : PrimeSpectrum B)
    (hp : p ∉ Dimension.badFibreLocus B A) :
    Module.Finite p.asIdeal.ResidueField (p.asIdeal.Fiber A) := by
  have halg : Algebra.IsAlgebraic p.asIdeal.ResidueField (p.asIdeal.Fiber A) := by
    simpa only [Dimension.badFibreLocus, Set.mem_ofPred_eq,
      Algebra.transcendental_iff_not_isAlgebraic, not_not] using hp
  let := halg
  exact Algebra.IsIntegral.finite

/-- Any field-valued point over a good parameter has a finite set of lifts.
The target field may have arbitrary transcendence degree over the ground field;
only algebraicity of the finite-type *fibre algebra over its residue field* is used. -/
theorem finite_relativeHom_of_not_bad (L : Type*) [Field L] [Algebra B L]
    (hgood : kernelPoint (algebraMap B L) ∉ Dimension.badFibreLocus B A) :
    Finite (A →ₐ[B] L) := by
  let p := kernelPoint (algebraMap B L)
  have hunit : p.asIdeal.primeCompl ≤ (IsUnit.submonoid L).comap (algebraMap B L) := by
    intro b hb
    exact isUnit_iff_ne_zero.mpr hb
  let φ := Ideal.ResidueField.lift p.asIdeal (algebraMap B L) le_rfl hunit
  let : Algebra p.asIdeal.ResidueField L := φ.toAlgebra
  let : IsScalarTower B p.asIdeal.ResidueField L :=
    IsScalarTower.of_algebraMap_eq' (by
      ext b
      exact (Ideal.ResidueField.lift_algebraMap p.asIdeal (algebraMap B L)
        le_rfl hunit b).symm)
  let : Module.Finite p.asIdeal.ResidueField (p.asIdeal.Fiber A) :=
    moduleFinite_fibre_of_not_bad B A p hgood
  obtain ⟨_, hM⟩ := exists_uniform_algHom_bound p.asIdeal.ResidueField (p.asIdeal.Fiber A)
  let : Finite (p.asIdeal.Fiber A →ₐ[p.asIdeal.ResidueField] L) := (hM L).1
  exact Finite.of_equiv _ (AlgHom.liftEquiv B p.asIdeal.ResidueField A L).symm

/-- In particular, good parameters have finite geometric point fibres, not merely
finite rational fibres in a finite field. -/
theorem finite_geometric_relativeHom_of_not_bad (K : Type*) [Field K] [Algebra B K]
    (hgood : kernelPoint (algebraMap B K) ∉ Dimension.badFibreLocus B A) :
    Finite (A →ₐ[B] AlgebraicClosure K) := by
  apply finite_relativeHom_of_not_bad B A (AlgebraicClosure K)
  have heq : kernelPoint (algebraMap B (AlgebraicClosure K)) =
      kernelPoint (algebraMap B K) := by
    apply PrimeSpectrum.ext
    change RingHom.ker (algebraMap B (AlgebraicClosure K)) = RingHom.ker (algebraMap B K)
    rw [IsScalarTower.algebraMap_eq B K (AlgebraicClosure K)]
    exact RingHom.ker_comp_of_injective _ (algebraMap K (AlgebraicClosure K)).injective
  rwa [heq]

end GoodAlgebras

section UniformGoodAlgebras

variable (k : Type*) (B A : Type u) [Field k] [CommRing B] [CommRing A]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
  [Algebra.FiniteType k B] [Algebra.FiniteType B A]

/-- Uniform good-fibre bound for any fixed finite-type family. The specialization
of the full base algebra is quantified after the constant, as are the field and
its algebraic extension structure. This is the algebra-family interface used for
all incidence charts below. -/
theorem exists_uniform_good_relativeHom_bound :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
      [Algebra B K] [IsScalarTower k B K],
      kernelPoint (algebraMap B K) ∉ Dimension.badFibreLocus B A →
        Finite (A →ₐ[B] K) ∧ Nat.card (A →ₐ[B] K) ≤ M := by
  let : Algebra.FiniteType k A := Algebra.FiniteType.trans (R := k) (S := B) (A := A)
    inferInstance inferInstance
  obtain ⟨M, hM⟩ := exists_uniform_finite_geometric_pointFibre_bound
    (IsScalarTower.toAlgHom k B A)
  refine ⟨M, ?_⟩
  intro K _ _ _ _ _ hgood
  let : Finite (A →ₐ[B] AlgebraicClosure K) :=
    finite_geometric_relativeHom_of_not_bad B A K hgood
  let eg := relativeHomEquivPointFibre (k := k) (B := B) (A := A)
    (L := AlgebraicClosure K)
  have hgeom := Finite.of_equiv _ eg
  have hg : (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).comp
      (IsScalarTower.toAlgHom k B K) = IsScalarTower.toAlgHom k B (AlgebraicClosure K) := by
    ext b
    exact (IsScalarTower.algebraMap_apply B K (AlgebraicClosure K) b).symm
  obtain ⟨_, hf, hc⟩ := hM K (IsScalarTower.toAlgHom k B K) (by rwa [hg])
  let := hf
  let er := relativeHomEquivPointFibre (k := k) (B := B) (A := A) (L := K)
  refine ⟨Finite.of_equiv _ er.symm, ?_⟩
  rw [Nat.card_congr er]
  exact hc

end UniformGoodAlgebras

/- ## All colorings and all prescribed root maps -/

open Incidence

section RootedCopies

variable {R U κ K : Type*} {b d : ℕ} (F : SimpleGraph (R ⊕ U)) [CommRing K]

/-- All injective graph copies with a prescribed tagged root map. No coloring is
fixed, and no induced-copy condition is imposed. -/
abbrev RootedCopies (c : Coefficients κ b d K) (w : R → Vertex b K) :=
  {f : SimpleGraph.Copy F (polynomialGraph c) // ∀ r, f (Sum.inl r) = w r}

/-- A larger fibre fixing only the root coordinates. Each copy chooses its own
proper coloring, including root tags. Bounding this fibre bounds every tagged
root map with those coordinates. -/
abbrev CoordinateRootedCopies (c : Coefficients κ b d K) (w : R → Fin b → K) :=
  {f : SimpleGraph.Copy F (polynomialGraph c) // ∀ r, (f (Sum.inl r)).2 = w r}

/-- A copy supplies its own proper coloring; thus disconnected graphs and isolated
vertices require no additional hypothesis. -/
def coordinateCopiesToColorings (c : Coefficients κ b d K) (w : R → Fin b → K) :
    CoordinateRootedCopies F c w → Σ χ : F.Coloring Bool, Incidence.RootedCopy χ c w :=
  fun f => ⟨copyColoring f.1, f.1, (fun _ => rfl), f.2⟩

theorem coordinateCopiesToColorings_injective (c : Coefficients κ b d K)
    (w : R → Fin b → K) : Function.Injective (coordinateCopiesToColorings F c w) := by
  intro f g h
  apply Subtype.ext
  exact congrArg (fun p : Σ χ : F.Coloring Bool, Incidence.RootedCopy χ c w => p.2.1) h

/-- Forgetting root tags only enlarges the fibre. -/
def rootedCopiesToCoordinates (c : Coefficients κ b d K) (w : R → Vertex b K) :
    RootedCopies F c w → CoordinateRootedCopies F c (fun r => (w r).2) :=
  fun f => ⟨f.1, fun r => congrArg Prod.snd (f.2 r)⟩

theorem rootedCopiesToCoordinates_injective (c : Coefficients κ b d K)
    (w : R → Vertex b K) : Function.Injective (rootedCopiesToCoordinates F c w) := by
  intro f g h
  apply Subtype.ext
  exact congrArg (fun f : CoordinateRootedCopies F c (fun r => (w r).2) => f.1) h

/-- Noninjective root maps have no injective copies, over any target ring and
regardless of whether their parameter is good. -/
theorem isEmpty_rootedCopies_of_not_injective (c : Coefficients κ b d K)
    (w : R → Vertex b K) (hw : ¬ Function.Injective w) : IsEmpty (RootedCopies F c w) := by
  refine ⟨fun f => hw ?_⟩
  intro r s hrs
  apply Sum.inl_injective
  apply f.1.injective
  change f.1 (Sum.inl r) = f.1 (Sum.inl s)
  rw [f.2 r, f.2 s]
  exact hrs

/-- The zero-fibre assertion does not use a finite-field or good-parameter assumption. -/
theorem card_rootedCopies_eq_zero_of_not_injective (c : Coefficients κ b d K)
    (w : R → Vertex b K) (hw : ¬ Function.Injective w) :
    Nat.card (RootedCopies F c w) = 0 := by
  let := isEmpty_rootedCopies_of_not_injective F c w hw
  exact Nat.card_of_isEmpty

end RootedCopies

section GeneralCoefficientBlocks

variable {R U κ : Type u} [Fintype R] [Fintype U] {b d : ℕ}
  (F : SimpleGraph (R ⊕ U))

/-- The same bad predicate as `Incidence.badParameterTuples`, with an arbitrary
fixed type of coefficient blocks instead of the application-specific choice `κ = U`.
All proper colorings and all their principal collision charts occur. -/
def badParameterTuplesFor (K : Type*) [Field K] [Algebra GroundField K] :
    Set (Coefficients κ b d K × (R → Fin b → K)) :=
  {p | kernelPoint (parameterPoint p.1 p.2).toRingHom ∈
    ⋃ i : EmbeddingChart F b,
      Dimension.badFibreLocus (ParameterAlgebra R κ b d) (ChartAlgebra i.1 κ d i.2)}

/-- For any fixed finite set of coefficient blocks, all coordinate-rooted copies
have a uniform bound away from the actual chart bad locus. This stronger form
counts copies with every possible root tag, not only a selected proper coloring.
No balancedness, edge count, or interpolation-degree condition is needed. -/
theorem exists_uniform_coordinateRootedCopies_bound [Finite κ] (b d : ℕ) :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K]
      [Algebra.IsAlgebraic GroundField K]
      (c : Coefficients κ b d K) (w : R → Fin b → K),
      (c, w) ∉ badParameterTuplesFor F K →
        Finite (CoordinateRootedCopies F c w) ∧
          Nat.card (CoordinateRootedCopies F c w) ≤ M := by
  classical
  choose C hC using fun i : EmbeddingChart F b =>
    exists_uniform_good_relativeHom_bound GroundField (ParameterAlgebra R κ b d)
      (ChartAlgebra i.1 κ d i.2)
  refine ⟨∑ χ : F.Coloring Bool, ∑ γ : Chart χ b, C ⟨χ, γ⟩, ?_⟩
  intro K _ _ _ c w hgood
  let : Algebra (ParameterAlgebra R κ b d) K := (parameterPoint c w).toRingHom.toAlgebra
  have hg (i : EmbeddingChart F b) : kernelPoint (algebraMap (ParameterAlgebra R κ b d) K) ∉
      Dimension.badFibreLocus (ParameterAlgebra R κ b d) (ChartAlgebra i.1 κ d i.2) := by
    intro hi
    exact hgood (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hchart (i : EmbeddingChart F b) := hC i K (hg i)
  have hc : coefficientsAt (κ := κ) R b d K = c := by
    funext a t
    exact parameterPoint_coefficient c w a t
  have hw : rootsAt (R := R) κ b d K = w := by
    funext r j
    exact parameterPoint_root c w r j
  have hχ (χ : F.Coloring Bool) :
      Finite (Incidence.RootedCopy χ c w) ∧
        Nat.card (Incidence.RootedCopy χ c w) ≤ ∑ γ : Chart χ b, C ⟨χ, γ⟩ := by
    let : ∀ γ : Chart χ b,
        Finite (ChartAlgebra χ κ d γ →ₐ[ParameterAlgebra R κ b d] K) :=
      fun γ => (hchart ⟨χ, γ⟩).1
    refine ⟨?_, ?_⟩
    · simpa only [hc, hw] using
        finite_rootedCopy_of_finite_charts (κ := κ) (b := b) (d := d) (K := K) χ
    · have h := (card_rootedCopy_le_sum (κ := κ) (b := b) (d := d) (K := K) χ).trans
        (Finset.sum_le_sum (fun γ _ => (hchart ⟨χ, γ⟩).2))
      simpa only [hc, hw] using h
  let : ∀ χ : F.Coloring Bool, Finite (Incidence.RootedCopy χ c w) := fun χ => (hχ χ).1
  refine ⟨Finite.of_injective (coordinateCopiesToColorings F c w)
    (coordinateCopiesToColorings_injective F c w), ?_⟩
  calc
    Nat.card (CoordinateRootedCopies F c w) ≤
        Nat.card (Σ χ : F.Coloring Bool, Incidence.RootedCopy χ c w) :=
      Nat.card_le_card_of_injective _ (coordinateCopiesToColorings_injective F c w)
    _ = ∑ χ : F.Coloring Bool, Nat.card (Incidence.RootedCopy χ c w) := Nat.card_sigma
    _ ≤ _ := Finset.sum_le_sum (fun χ _ => (hχ χ).2)

/-- The arbitrary-block, algebraic-extension version for actual tagged root maps.
The conclusion holds for all root maps; injectivity is not an extra hypothesis. -/
theorem exists_uniform_rootedCopies_bound [Finite κ] (b d : ℕ) :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K]
      [Algebra.IsAlgebraic GroundField K]
      (c : Coefficients κ b d K) (w : R → Vertex b K),
      (c, fun r => (w r).2) ∉ badParameterTuplesFor F K →
        Finite (RootedCopies F c w) ∧ Nat.card (RootedCopies F c w) ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_coordinateRootedCopies_bound (κ := κ) F b d
  refine ⟨M, ?_⟩
  intro K _ _ _ c w hgood
  obtain ⟨hf, hc⟩ := hM K c (fun r => (w r).2) hgood
  let := hf
  exact ⟨Finite.of_injective (rootedCopiesToCoordinates F c w)
    (rootedCopiesToCoordinates_injective F c w),
    (Nat.card_le_card_of_injective _ (rootedCopiesToCoordinates_injective F c w)).trans hc⟩

end GeneralCoefficientBlocks

/- ## Direct interfaces for the existing incidence bad-parameter predicate -/

section IncidenceInterface

variable {R U : Type} [Fintype R] [Fintype U]
  (F : SimpleGraph (R ⊕ U)) (b d : ℕ)

/-- At the application-specific choice of coefficient blocks, the general bad
predicate is definitionally the already constructed incidence bad predicate. -/
theorem badParameterTuplesFor_eq_incidence (K : Type*) [Field K] [Algebra GroundField K] :
    badParameterTuplesFor (κ := U) (b := b) (d := d) F K =
      Incidence.badParameterTuples (b := b) (d := d) F K := rfl

/-- Uniformly bound all rooted copies fixing the root coordinates, simultaneously
for every finite extension of `F₂` and every coefficient/root tuple outside the
existing incidence bad locus. Root tags and proper colorings are unrestricted. -/
theorem exists_uniform_good_coordinateRootedCopies_bound :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K]
      (c : Coefficients U b d K) (w : R → Fin b → K),
      (c, w) ∉ Incidence.badParameterTuples F K →
        Finite (CoordinateRootedCopies F c w) ∧
          Nat.card (CoordinateRootedCopies F c w) ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_coordinateRootedCopies_bound (κ := U) F b d
  refine ⟨M, ?_⟩
  intro K _ _ _ c w hgood
  exact hM K c w hgood

/-- **Uniform good-root-fibre theorem.** The same constant works for every finite
field over `F₂`, every polynomial coefficient tuple, and every tagged root map.
For a good tuple it bounds the number of actual injective graph homomorphisms
with precisely that root map. A noninjective root map has zero copies separately.
There is no balancedness, edge-count, degree, or bipartiteness hypothesis on `F`. -/
theorem exists_uniform_good_rootedCopies_bound :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K]
      (c : Coefficients U b d K) (w : R → Vertex b K),
      (c, fun r => (w r).2) ∉ Incidence.badParameterTuples F K →
        Finite (RootedCopies F c w) ∧ Nat.card (RootedCopies F c w) ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_rootedCopies_bound (κ := U) F b d
  refine ⟨M, ?_⟩
  intro K _ _ _ c w hgood
  exact hM K c w hgood

/-- Cardinality-only API with the fibre expanded, for averaging polynomial graphs.
This statement needs no auxiliary coloring or chart notation at the call site. -/
theorem exists_uniform_good_copy_bound :
    ∃ M : ℕ, ∀ (K : Type*) [Field K] [Algebra GroundField K] [Fintype K]
      (c : Coefficients U b d K) (w : R → Vertex b K),
      (c, fun r => (w r).2) ∉ Incidence.badParameterTuples F K →
        Nat.card {f : SimpleGraph.Copy F (polynomialGraph c) //
          ∀ r, f (Sum.inl r) = w r} ≤ M := by
  obtain ⟨M, hM⟩ := exists_uniform_good_rootedCopies_bound F b d
  exact ⟨M, fun K _ _ _ c w hgood => (hM K c w hgood).2⟩

end IncidenceInterface

end Erdos571.AlgebraicLower.GoodFibres
