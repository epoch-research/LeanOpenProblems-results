import FormalConjecturesUtil

/-! Partial derivatives on a function field over a separating transcendence basis, via Kähler
base change. No finite-degree bound or finite cardinality of the basis is needed. -/

noncomputable section
namespace Erdos104.ParamDeriv
open TensorProduct KaehlerDifferential

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Extend a `k`-derivation across a formally étale algebra. -/
def extend (B : Type*) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (d : Derivation k A A) : Derivation k B B :=
  let f := (Algebra.linearMap A B).comp d.liftKaehlerDifferential
  (((f.liftBaseChange B).comp (tensorKaehlerEquivOfFormallyEtale k A B).symm.toLinearMap).compDer (D k B))

@[simp] theorem extend_map (B : Type*) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] (d : Derivation k A A) (x : A) :
    extend B d (algebraMap A B x) = algebraMap A B (d x) := by
  simp [extend, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, Derivation.liftKaehlerDifferential_comp_D]

/-- Transport a derivation across a `k`-algebra equivalence. -/
def push (d : Derivation k A A) {B : Type*} [CommRing B] [Algebra k B] (f : A ≃ₐ[k] B) : Derivation k B B where
  toLinearMap := f.toLinearMap.comp (d.toLinearMap.comp f.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' := fun x y ↦ by simp [smul_eq_mul]

@[simp] theorem push_apply (d : Derivation k A A) {B : Type*} [CommRing B] [Algebra k B]
    (f : A ≃ₐ[k] B) (b : B) : push d f b = f (d (f.symm b)) := rfl

open MvPolynomial IntermediateField in
/-- Partial differentiations in a separating transcendence basis (any cardinality). -/
theorem partials {k E ι : Type*} [Field k] [Field E] [Algebra k E]
    {t : ι → E} [DecidableEq ι] (ht : AlgebraicIndependent k t)
    [Algebra.IsSeparable (adjoin k (Set.range t)) E] :
    ∃ d : ι → Derivation k E E, ∀ i j, d i (t j) = if i=j then 1 else 0 := by
  let A := MvPolynomial ι k
  let F := FractionRing A
  let B := adjoin k (Set.range t)
  let f : F ≃ₐ[k] B := ht.aevalEquivField
  have : Algebra.FormallyEtale A F := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let d (i : ι) : Derivation k F F := extend F (pderiv i)
  let e (i : ι) : Derivation k B B := push (d i) f
  have : Algebra.FormallyEtale B E := Algebra.FormallyEtale.of_isSeparable B E
  refine ⟨fun i ↦ extend E (e i), fun i j ↦ ?_⟩
  have hj : algebraMap (↥B) E (f (algebraMap A F (X j))) = t j := by
    rw [IntermediateField.algebraMap_apply]
    exact (ht.aevalEquivField_algebraMap_apply_coe _).trans (aeval_X _ _)
  rw [← hj, extend_map]
  simp only [e, push_apply, AlgEquiv.symm_apply_apply]
  change algebraMap B E (f (extend F (pderiv i) (algebraMap A F (X j)))) = _
  rw [extend_map,pderiv_X]
  by_cases h : i=j <;> simp [h,eq_comm]

open IntermediateField in
/-- Algebraic independence suffices in characteristic zero; the ambient field may contain
arbitrarily many other independent variables. -/
theorem freePartials {k E ι : Type*} [Field k] [Field E] [CharZero k] [Algebra k E]
    {t : ι → E} [DecidableEq ι] (ht : AlgebraicIndependent k t) :
    ∃ d : ι → Derivation k E E, ∀ i j, d i (t j) = if i=j then 1 else 0 := by
  classical
  obtain ⟨S, hS, hbase⟩ := exists_isTranscendenceBasis_superset ht.to_subtype_range
  let f (i : ι) : S := ⟨t i, hS (Set.mem_range_self i)⟩
  have := hbase.isAlgebraic_field
  obtain ⟨D, hD⟩ := partials hbase.1
  refine ⟨fun i ↦ D (f i), fun i j ↦ ?_⟩
  have hf : f i = f j ↔ i = j := ⟨fun e ↦ ht.injective (congrArg Subtype.val e), congrArg f⟩
  simpa only [hf] using hD (f i) (f j)

end Erdos104.ParamDeriv
