import FormalConjecturesUtil

/-! Realize a finite collection of field labels in the complex numbers, preserving
all additions, products, quotients, and comparisons for equality. -/

namespace Erdos104.ComplexModel
open Cardinal IntermediateField
noncomputable section

/-- Any countable field of characteristic zero embeds in `ℂ`, with no compatible
algebra on the ambient field prescribed. -/
theorem countable_embed (F : Type*) [Field F] [CharZero F] [Countable F] : Nonempty (F →+* ℂ) := by
  classical
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℚ F
  obtain ⟨u,hu⟩ := exists_isTranscendenceBasis ℚ ℂ
  have inf : Infinite u := by
    apply Cardinal.aleph0_le_mk_iff.mp
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hu
      (Cardinal.mk_le_aleph0_iff.mpr inferInstance) (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)]
    exact Cardinal.aleph0_le_mk ℂ
  obtain ⟨v,hv⟩ := exists_injective_nat s
  let t : s → u := fun a => Infinite.natEmbedding u (v a)
  have hcomp := hu.1.comp t ((Infinite.natEmbedding u).injective.comp hv)
  let R := Algebra.adjoin ℚ (Set.range ((↑) : s → F))
  let φ : R →+* ℂ := (MvPolynomial.aeval (Subtype.val ∘ t)).toRingHom.comp hs.1.aevalEquiv.symm.toRingHom
  let : Algebra R ℂ := φ.toAlgebra
  let : Module.IsTorsionFree R ℂ := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraicIndependent_iff_injective_aeval.mp hcomp).comp hs.1.aevalEquiv.symm.injective)
  let : Algebra.IsAlgebraic R F := hs.isAlgebraic
  exact ⟨(IsAlgClosed.lift : F →ₐ[R] ℂ).toRingHom⟩

/-- A countable set of scalars in any characteristic-zero field sits in a subfield
with a complex model. No cardinal bound on the original field is necessary. -/
theorem subfield_embed {F : Type*} [Field F] [CharZero F] (S : Set F) (hS : S.Countable) :
    ∃ K : Subfield F, S ⊆ K ∧ Nonempty (K →+* ℂ) := by
  classical
  let K := Subfield.closure S
  have : Countable K := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max S).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hS) le_rfl)
  exact ⟨K,Subfield.subset_closure,countable_embed K⟩

theorem finite_embed {F : Type*} [Field F] [CharZero F] (S : Finset F) :
    ∃ K : Subfield F, (S : Set F) ⊆ K ∧ Nonempty (K →+* ℂ) := subfield_embed (F:=F) (S : Set F) S.countable_toSet

end
end Erdos104.ComplexModel
