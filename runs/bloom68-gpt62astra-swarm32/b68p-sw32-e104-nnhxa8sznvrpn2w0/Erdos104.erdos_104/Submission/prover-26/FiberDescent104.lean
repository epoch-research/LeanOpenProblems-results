import Submission.MixedTaylor104

/-!
# Scalar descent from all common fibers

Over a characteristic-zero base, an element of a field extension can be separated from
any other embedding of itself unless it lies in the base.  Applied after identifying two
transcendental coordinates this turns a condition on arbitrary common fibers into equality
with a single rational function on both factors.
-/

namespace Erdos104.FiberDescent

open scoped TensorProduct IntermediateField.adjoin

universe u
noncomputable section

/-- Amalgamate arbitrary embeddings of fields over a common field. -/
theorem joint (L F G : Type u) [Field L] [Field F] [Field G] [Algebra L F] [Algebra L G] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra L E), Nonempty ((F →ₐ[L] E) × (G →ₐ[L] E)) := by
  classical
  let T := F ⊗[L] G
  have : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    L F G (algebraMap L F).injective (algebraMap L G).injective
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let := Ideal.Quotient.field m
  exact ⟨T ⧸ m, inferInstance, inferInstance,
    ⟨(Ideal.Quotient.mkₐ L m).comp Algebra.TensorProduct.includeLeft,
     (Ideal.Quotient.mkₐ L m).comp Algebra.TensorProduct.includeRight⟩⟩

/-- Extend an embedding of a subfield, allowing expansion of the target. -/
theorem extendInOverfield {L A F U : Type u} [Field L] [Field A] [Field F] [Field U] [Algebra L A]
    [Algebra L F] [Algebra A F] [IsScalarTower L A F] [Algebra L U] (f : A →ₐ[L] U) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (l : F →ₐ[L] E) (r : U →ₐ[L] E),
      ∀ a, l (algebraMap A F a) = r (f a) := by
  let : Algebra A U := f.toRingHom.toAlgebra
  have : IsScalarTower L A U := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  obtain ⟨E, _, _, ⟨l, r⟩⟩ := joint A F U
  let : Algebra L E := ((algebraMap A E).comp (algebraMap L A)).toAlgebra
  have : IsScalarTower L A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨E, inferInstance, inferInstance, l.restrictScalars L, r.restrictScalars L, fun a => ?_⟩
  change l (algebraMap A F a) = r (algebraMap A U a)
  rw [l.commutes, r.commutes]

theorem exists_separating_embeddings {L F : Type u} [Field L] [Field F] [Algebra L F] [CharZero L]
    (x : F) (hx : x ∉ Set.range (algebraMap L F)) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra L E) (u v : F →ₐ[L] E), u x ≠ v x := by
  classical
  by_cases ha : IsAlgebraic L x
  · let A := IntermediateField.adjoin L ({x} : Set F)
    let a := IntermediateField.AdjoinSimple.gen L x
    let : FiniteDimensional L A := IntermediateField.adjoin.finiteDimensional ha.isIntegral
    let C := AlgebraicClosure L
    let i : A →ₐ[L] C := IsAlgClosed.lift
    have hn : i a ∉ Set.range (algebraMap L C) := by
      rintro ⟨b, hb⟩
      have eq : algebraMap L A b = a := i.injective ((i.commutes b).trans hb)
      exact hx ⟨b, congrArg Subtype.val eq⟩
    let : IsGalois L C := IsAlgClosure.isGalois ..
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at hn
    push Not at hn
    obtain ⟨g,hg⟩ := hn
    obtain ⟨E, _, _, j, m, h⟩ := extendInOverfield (F := F) i
    obtain ⟨V, _, _, q, r, h'⟩ := extendInOverfield (F := F) (m.comp (g.toAlgHom.comp i))
    refine ⟨V, inferInstance, inferInstance, q, r.comp j, fun hh => hg ?_⟩
    apply m.injective; apply r.injective
    change r ((m.comp (g.toAlgHom.comp i)) a) = r (m (i a))
    rw [← h' a, ← h a]; exact hh
  · let : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
    have hi : AlgebraicIndepOn L id {x} := algebraicIndependent_unique_type_iff.mpr ha
    obtain ⟨s,hs,ht⟩ := exists_isTranscendenceBasis_superset hi
    obtain ⟨D,hD⟩ := EulerDeriv.exists_derivation_with_values ht (fun _ => 1)
    have hx₁ : D x = 1 := hD (⟨x,hs rfl⟩ : s)
    let : Algebra L (LaurentSeries F) := ((algebraMap (PowerSeries F) (LaurentSeries F)).comp
      (algebraMap L (PowerSeries F))).toAlgebra
    let v : PowerSeries F →ₐ[L] LaurentSeries F :=
      { algebraMap (PowerSeries F) (LaurentSeries F) with commutes' := fun _ => rfl }
    refine ⟨LaurentSeries F, inferInstance, inferInstance, v.comp (MixedTaylor.taylorHom D),
      v.comp (MixedTaylor.constants (.id L F)), ?_⟩
    intro he
    have hh := congrArg (PowerSeries.coeff 1)
      (IsFractionRing.injective (PowerSeries F) (LaurentSeries F) he)
    simp [hx₁] at hh

/-- If an element agrees with the other factor under all specializations into a common
field, it comes from the base and the base values are the same. -/
theorem common_scalar_of_all_embeddings {L F G : Type u} [Field L] [Field F] [Field G]
    [Algebra L F] [Algebra L G] [CharZero L] (x : F) (y : G)
    (h : ∀ (E : Type u) [Field E] [Algebra L E] (u : F →ₐ[L] E) (v : G →ₐ[L] E), u x = v y) :
    ∃ a : L, algebraMap L F a = x ∧ algebraMap L G a = y := by
  have hx : x ∈ Set.range (algebraMap L F) := by
    by_contra hn
    obtain ⟨W,_,_,a,b,hab⟩ := exists_separating_embeddings x hn
    obtain ⟨E,_,_,⟨l,r⟩⟩ := joint L W G
    exact hab (l.injective ((h E (l.comp a) r).trans (h E (l.comp b) r).symm))
  obtain ⟨a,ha⟩ := hx
  obtain ⟨E,_,_,⟨l,r⟩⟩ := joint L F G
  exact ⟨a, ha, r.injective ((r.commutes _).trans ((l.commutes _).symm.trans (ha ▸ h E l r)))⟩

/-- Evaluate a univariate rational function at a transcendental element. -/
def atTrans {k F : Type*} [Field k] [Field F] [Algebra k F] {z : F} (hz : Transcendental k z) :
    RatFunc k →ₐ[k] F :=
  RatFunc.liftAlgHom (Polynomial.aeval z)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp hz))

@[simp] lemma atTrans_X {k F : Type*} [Field k] [Field F] [Algebra k F] {z : F}
    (hz : Transcendental k z) : atTrans hz RatFunc.X = z := by
  simp [atTrans, RatFunc.liftAlgHom_apply]

/-- Single-valuedness under all equal-coordinate specializations is exactly shared
rational dependence in characteristic zero. -/
theorem common_rat_of_all_embeddings {k F G : Type u} [Field k] [Field F] [Field G]
    [Algebra k F] [Algebra k G] [CharZero k] (x : F × F) (y : G × G)
    (hx : Transcendental k x.1) (hy : Transcendental k y.1)
    (h : ∀ (E : Type u) [Field E] [Algebra k E] (φ : F →ₐ[k] E) (ψ : G →ₐ[k] E),
      φ x.1 = ψ y.1 → φ x.2 = ψ y.2) :
    ∃ r : RatFunc k, atTrans hx r = x.2 ∧ atTrans hy r = y.2 := by
  let L := RatFunc k
  let α := atTrans hx; let β := atTrans hy
  let : Algebra L F := α.toRingHom.toAlgebra
  let : Algebra L G := β.toRingHom.toAlgebra
  have : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq fun a => (α.commutes a).symm
  have : IsScalarTower k L G := IsScalarTower.of_algebraMap_eq fun a => (β.commutes a).symm
  apply common_scalar_of_all_embeddings (L := L) x.2 y.2
  intro E _ _ φ ψ
  let : Algebra k E := ((algebraMap L E).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  apply h E (φ.restrictScalars k) (ψ.restrictScalars k)
  change φ x.1 = ψ y.1
  have hφ : φ (α RatFunc.X) = algebraMap L E RatFunc.X := φ.commutes RatFunc.X
  have hψ : ψ (β RatFunc.X) = algebraMap L E RatFunc.X := ψ.commutes RatFunc.X
  simpa [α, β] using hφ.trans hψ.symm

/-- The mixed branch argument plus scalar descent, with a *common* rational function
for the two factors. -/
theorem common_rat_of_lens_square {k F G K : Type u} [Field k] [Field F] [Field G] [Field K]
    [Algebra k F] [Algebra k G] [CharZero k] [IsAlgClosed k] [FinTrdeg k F]
    [Algebra (F ⊗[k] G) K] [IsFractionRing (F ⊗[k] G) K]
    (x : F × F) (y : G × G) (hx : Transcendental k x.1) (hy : Transcendental k y.1)
    (hs : IsSquare (algebraMap (F ⊗[k] G) K (MixedTaylor.tensorDisc x y))) :
    ∃ r : RatFunc k, atTrans hx r = x.2 ∧ atTrans hy r = y.2 := by
  apply common_rat_of_all_embeddings x y hx hy
  intro E _ _ φ ψ h
  exact MixedTaylor.second_eq_of_mixed_square φ ψ x y hs
    (fun ⟨a,ha⟩ => hx (ha ▸ isAlgebraic_algebraMap a)) h

end
end Erdos104.FiberDescent
