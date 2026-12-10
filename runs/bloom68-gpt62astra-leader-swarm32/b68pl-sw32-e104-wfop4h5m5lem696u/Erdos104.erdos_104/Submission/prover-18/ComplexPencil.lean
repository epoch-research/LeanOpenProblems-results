import Submission.PencilField

/-! # Realizing the generic pencil over a rational function field in characteristic zero

The enlarged field of constants is abstractly complex. The isomorphism is not generally
`ℂ`-linear, but can fix an arbitrary countable set of named constants (indeed, a countable
coefficient field). -/

noncomputable section

namespace Erdos104.PencilField

open Set Cardinal
open scoped IntermediateField Cardinal

section Compare
variable {k A B : Type} [Field k] [Countable k] [Field A] [Field B] [Algebra k A] [Algebra k B]
    [IsAlgClosed A] [IsAlgClosed B]

/-- Uncountable algebraically closed fields of equal cardinality are isomorphic *over*
a specified countable common field. -/
theorem equiv_over_countable (hun : ℵ₀ < #A) (hcard : #A = #B) : Nonempty (A ≃ₐ[k] B) := by
  have hB : ℵ₀ < #B := hcard ▸ hun
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k A
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis k B
  have cs := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0 hun
  have ct := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0 hB
  obtain ⟨v⟩ := Cardinal.eq.mp (cs.symm.trans (hcard.trans ct))
  let A' := Algebra.adjoin k (Set.range ((↑) : s→A))
  let B' := Algebra.adjoin k (Set.range ((↑) : t→B))
  have : IsAlgClosure A' A := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have : IsAlgClosure B' B := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let f : A' ≃ₐ[k] B' := (hs.1.aevalEquiv.symm.trans (MvPolynomial.renameEquiv k v)).trans ht.1.aevalEquiv
  let e := IsAlgClosure.equivOfEquiv A B f.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f:=e) (fun x ↦ ?_)⟩
  rw [IsScalarTower.algebraMap_apply k A' A,IsScalarTower.algebraMap_apply k B' B]
  exact (IsAlgClosure.equivOfEquiv_algebraMap A B f.toRingEquiv _).trans (congrArg _ (f.commutes x))

end Compare

section Size
variable {E Ω ι : Type} [Field E] [Field Ω] [Algebra E Ω] [Algebra ℂ Ω] [Finite ι]

/-- The bound depends only on the number of pencil parameters, not on the ambient field. -/
theorem cardinal_constants (t : ι→E) (T : E) (v : ι→Ω) : #(closedConstants ℂ t T v) = #ℂ := by
  let B := constants ℂ t T v
  have h : #B ≤ #ℂ := by
    let z := Sum.elim v fun i ↦ algebraMap E Ω (t i) - v i * algebraMap E Ω T
    exact (IntermediateField.cardinalMk_adjoin_le ℂ (range z)).trans <|
      max_le (max_le le_rfl <| (lt_aleph0_of_finite (range z)).le.trans (aleph0_le_mk ℂ)) (aleph0_le_mk ℂ)
  have : Module.IsTorsionFree B (algebraicClosure B Ω) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (algebraMap B (algebraicClosure B Ω)).injective
  exact le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max B (algebraicClosure B Ω)).trans <| max_le h (aleph0_le_mk ℂ))
    (mk_le_of_injective (algebraMap ℂ (closedConstants ℂ t T v)).injective)

/-- The identification can fix any named countable coefficient field. For later analytic
arguments this does not assert a `ℂ`-linear specialization of the original model. -/
theorem equiv_constants [IsAlgClosed Ω] (t : ι→E) (T : E) (v : ι→Ω)
    {k : Type} [Field k] [Countable k] (i : k →+* ℂ) :
    ∃ e : ℂ ≃+* closedConstants ℂ t T v, ∀a:k, e (i a) = algebraMap ℂ _ (i a) := by
  let D := closedConstants ℂ t T v
  let B := constants ℂ t T v
  have : Module.IsTorsionFree B (algebraicClosure B Ω) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 (algebraMap B (algebraicClosure B Ω)).injective
  have : IsAlgClosed D := IsAlgClosure.isAlgClosed B
  let : Algebra k ℂ := i.toAlgebra
  let : Algebra k D := ((algebraMap ℂ D).comp i).toAlgebra
  have hun : ℵ₀ < #ℂ := by simpa [mk_complex] using aleph0_lt_continuum
  obtain ⟨e⟩ := equiv_over_countable (k:=k) hun (cardinal_constants t T v).symm
  exact ⟨e.toRingEquiv,fun a ↦ e.commutes a⟩

end Size

section Box
variable {F E L Ω : Type*} [Field F] [Field E] [Field L] [Field Ω]
    [Algebra F E] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω]
    [Algebra F L] [Algebra L Ω] [IsScalarTower F L Ω] [Algebra.IsAlgebraic F E]

/-- A finite box of monomials spanning the original algebraic field over the rational
seed base still spans the compositum after changing from that base to the pencil. -/
theorem compositum_span {S : Set E} (hs : Submodule.span F S = ⊤) :
    (IntermediateField.adjoin L (range (algebraMap E Ω))).toSubalgebra.toSubmodule =
      Submodule.span L (algebraMap E Ω '' S) := by
  let f := IsScalarTower.toAlgHom F E Ω
  have : Algebra.IsAlgebraic F f.fieldRange := (AlgEquiv.ofInjectiveField f).isAlgebraic
  have h : f.fieldRange.toSubalgebra.toSubmodule = Submodule.span F (algebraMap E Ω '' S) := by
    change f.toLinearMap.range = Submodule.span F (f.toLinearMap '' S)
    rw [←LinearMap.map_span,hs,Submodule.map_top]
  change (IntermediateField.adjoin L (f.fieldRange : Set Ω)).toSubalgebra.toSubmodule = _
  rw [IntermediateField.adjoin_intermediateField_toSubalgebra_of_isAlgebraic_right]
  exact f.fieldRange.toSubalgebra.adjoin_eq_span_of_eq_span L h

end Box

section Rat
variable {D Ω : Type*} [Field D] [Field Ω] [Algebra D Ω]

def complexRatEquiv (e : ℂ ≃+* D) (z : Ω) (hz : Transcendental D z) : RatFunc ℂ ≃+* D⟮z⟯ :=
  (IsFractionRing.ringEquivOfRingEquiv (K:=RatFunc ℂ) (L:=RatFunc D) <| Polynomial.mapEquiv e).trans
    (RatFunc.algEquivOfTranscendental z hz).toRingEquiv

lemma complexRatEquiv_X (e : ℂ ≃+* D) (z : Ω) (hz : Transcendental D z) :
    (complexRatEquiv e z hz RatFunc.X : Ω) = z := by
  unfold complexRatEquiv
  simp only [RingEquiv.trans_apply,←RatFunc.algebraMap_X,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    Polynomial.mapEquiv_apply,Polynomial.map_X]
  exact RatFunc.algEquivOfTranscendental_X z hz

lemma complexRatEquiv_C (e : ℂ ≃+* D) (z : Ω) (hz : Transcendental D z) (c : ℂ) :
    complexRatEquiv e z hz (RatFunc.C c) = algebraMap D _ (e c) := by
  unfold complexRatEquiv
  simp only [RingEquiv.trans_apply,←RatFunc.algebraMap_C,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    Polynomial.mapEquiv_apply,Polynomial.map_C]
  exact (RatFunc.algEquivOfTranscendental z hz).commutes (e c)

end Rat

section Model

variable {k E ι : Type} [Field k] [Field E] [Algebra ℂ E]

/-- A finite extension of the actual Mathlib `RatFunc ℂ` in which all original algebraic
identities can be read. Its `ℂ`-algebra structure need not agree with the old one except
on the specified coefficients `c : k →+* ℂ`. Any old spanning box over the original
transcendence coordinates still spans over this literal `RatFunc ℂ`. -/
structure CurveModel (c : k →+* ℂ) (T : E) (t : ι→E) where
  M : Type
  [field : Field M]
  [constantsAlg : Algebra ℂ M]
  [rationalAlg : Algebra (RatFunc ℂ) M]
  tower : IsScalarTower ℂ (RatFunc ℂ) M
  finite : FiniteDimensional (RatFunc ℂ) M
  j : E →+* M
  parameter : algebraMap (RatFunc ℂ) M RatFunc.X = j T
  coefficients : ∀ u : k, algebraMap ℂ M (c u) = j (algebraMap ℂ E (c u))
  moves : ∀ x : E, Transcendental ℂ x → Transcendental ℂ (j x)
  spans : ∀ S : Set E, Submodule.span (IntermediateField.adjoin ℂ (range (block T t))) S = ⊤ →
    Submodule.span (RatFunc ℂ) (j '' S) = ⊤

set_option maxHeartbeats 2200000 in
/-- A canonical complex function-field model, retaining the pole-bounded monomial bank
and all originally nonconstant elements. Existence needs no choice of analytic path. -/
theorem complex_curve_model [Countable k] [Finite ι] [Algebra.EssFiniteType ℂ E]
    (c : k→+* ℂ) (T : E) (t : ι→E) (hb : IsTranscendenceBasis ℂ (block T t)) :
    Nonempty (CurveModel c T t) := by
  let Ω := Ambient ι E
  let v := slopes ι E
  let p := algebraMap E Ω
  let B := constants ℂ t T v
  let D := closedConstants ℂ t T v
  let L := (D : Type _)⟮p T⟯
  obtain ⟨hT,hx,NN,hN,hEN⟩ := pencil hb (independent_slopes ι E)
  change Transcendental D (p T) at hT
  change IntermediateField L Ω at NN
  change ∀ x : E, p x ∈ NN at hEN
  let M := IntermediateField.adjoin L (range p)
  have hle : M ≤ NN := IntermediateField.adjoin_le_iff.mpr (range_subset_iff.mpr hEN)
  have : FiniteDimensional L M := FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)
  let j := p.codRestrict M (fun x ↦ IntermediateField.subset_adjoin _ _ ⟨x,rfl⟩)
  let F := IntermediateField.adjoin ℂ (range (block T t))
  have hAlg : Algebra.IsAlgebraic F E := hb.isAlgebraic_field
  have : IsScalarTower ℂ D Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let L' := L.restrictScalars ℂ
  have htL : ∀ o, p (block T t o) ∈ L := by
    have hmem : p T ∈ L := IntermediateField.mem_adjoin_simple_self _ _
    have hin (y : Ω) (h : y∈B) : y∈L := by
      have hd : y ∈ D := mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨y,h⟩ : B))
      exact L.algebraMap_mem (⟨y,hd⟩ : D)
    rintro (_|i)
    · exact hmem
    · have h1 : v i ∈ B := IntermediateField.subset_adjoin _ _ ⟨Sum.inl i,rfl⟩
      have h2 : p (t i) - v i * p T ∈ B := IntermediateField.subset_adjoin _ _ ⟨Sum.inr i,rfl⟩
      simpa [block] using L.add_mem (hin _ h2) (L.mul_mem (hin _ h1) hmem)
  have hF : F ≤ L'.comap (IsScalarTower.toAlgHom ℂ E Ω) := IntermediateField.adjoin_le_iff.mpr
    (Set.range_subset_iff.mpr htL)
  let bmap := (p.comp F.val.toRingHom).codRestrict L (fun a ↦ hF a.2)
  let : Algebra F L := bmap.toAlgebra
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hspan (S : Set E) (hs : Submodule.span F S = ⊤) : Submodule.span L (j '' S) = ⊤ := by
    have h := compositum_span (L:=L) (Ω:=Ω) hs
    apply Submodule.map_injective_of_injective (f:=M.val.toLinearMap) M.val.injective
    rw [Submodule.map_top,LinearMap.map_span,Set.image_image]
    calc
      _ = Submodule.span L (p '' S) := by rfl
      _ = M.toSubalgebra.toSubmodule := h.symm
      _ = M.val.toLinearMap.range := by
        ext x
        exact ⟨fun hx ↦ ⟨⟨x,hx⟩,rfl⟩,fun ⟨u,hu⟩ ↦ hu ▸ u.2⟩
  obtain ⟨e,he⟩ := equiv_constants t T v c
  let r : RatFunc ℂ ≃+* L := complexRatEquiv e _ hT
  let : Algebra (RatFunc ℂ) L := r.toRingHom.toAlgebra
  let ratAlgM : Algebra (RatFunc ℂ) M := ((algebraMap L M).comp r.toRingHom).toAlgebra
  let : Algebra ℂ M := ((algebraMap L M).comp ((algebraMap D L).comp e.toRingHom)).toAlgebra
  let ratModM : Module (RatFunc ℂ) M := ratAlgM.toModule
  have : IsScalarTower (RatFunc ℂ) L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have tower : IsScalarTower ℂ (RatFunc ℂ) M := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap L M (algebraMap D L (e a)) = algebraMap L M (complexRatEquiv _ _ _ (RatFunc.C a))
    rw [complexRatEquiv_C]
  have hfin : FiniteDimensional (RatFunc ℂ) M := Module.Finite.of_equiv_equiv r.symm (RingEquiv.refl M) (by
    apply RingHom.ext; intro a; change algebraMap L M (r (r.symm a)) = algebraMap L M a; rw [r.apply_symm_apply])
  have hnew (a : ℂ) : algebraMap M Ω (algebraMap ℂ M a) = algebraMap D Ω (e a) := by
    change algebraMap M Ω (algebraMap L M (algebraMap D L (e a))) = _
    rw [←IsScalarTower.algebraMap_apply L M Ω,←IsScalarTower.algebraMap_apply D L Ω]
  refine ⟨⟨M,tower,hfin,j,?_,?_,?_,?_⟩⟩
  · apply Subtype.ext
    change algebraMap M Ω (algebraMap L M (r RatFunc.X)) = p T
    rw [←IsScalarTower.algebraMap_apply L M Ω]
    exact complexRatEquiv_X _ _ _
  · intro a
    apply Subtype.ext
    change algebraMap M Ω (algebraMap ℂ M (c a)) = p (algebraMap ℂ E (c a))
    rw [hnew,he]
    rw [←IsScalarTower.algebraMap_apply ℂ D Ω,IsScalarTower.algebraMap_apply ℂ E Ω]
  · intro x hmov halg
    apply hx x hmov
    exact halg.ringHom_of_comp_eq e (algebraMap M Ω) e.injective (RingHom.ext fun a ↦ (hnew a).symm)
  · intro S hs
    change Submodule.span (RatFunc ℂ) (j '' S) = ⊤
    rw [←Submodule.restrictScalars_span (M:=M) (RatFunc ℂ) L r.surjective (j '' S),hspan S hs]
    rfl

attribute [instance] CurveModel.field CurveModel.constantsAlg CurveModel.rationalAlg
attribute [instance] CurveModel.tower CurveModel.finite

end Model

end Erdos104.PencilField
