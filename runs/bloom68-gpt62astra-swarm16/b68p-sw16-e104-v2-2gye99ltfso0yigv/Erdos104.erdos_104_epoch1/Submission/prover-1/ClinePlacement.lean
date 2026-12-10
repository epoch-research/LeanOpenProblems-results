import Mathlib
set_option autoImplicit false
namespace Erdos104.ClineFold
open PowerSeries
variable {k K E Ω : Type*} [Field k] [Field K] [Field E] [Field Ω]
  [Algebra k K] [Algebra k E] [Algebra k Ω]
theorem transcendental_C_add_X_sq (r₀ : K) :
    Transcendental K (C r₀ + X ^ 2 : K⟦X⟧) := by
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.C r₀
  have hp : Transcendental K p := p.transcendental (by simp [p]) (by
    rw [show p.leadingCoeff = 1 from Polynomial.monic_X_pow_add_C r₀ (by decide)]
    exact one_mem _)
  have hcoe : Function.Injective (Polynomial.coeToPowerSeries.algHom K :
      Polynomial K →ₐ[K] K⟦X⟧) := by
    intro a b h
    exact Polynomial.coe_injective K (by simpa [PowerSeries.map_id] using h)
  have h := (isAlgebraic_algHom_iff _ hcoe (a := p)).not.mpr hp
  simpa [p, Transcendental, PowerSeries.map_id, add_comm] using h
theorem algebraicIndependent_fold_center {q₀ : K} (hq : Transcendental k q₀) (r₀ : K) :
    AlgebraicIndependent k ![C q₀, (C r₀ + X ^ 2 : K⟦X⟧)] := by
  have hq' := algebraicIndependent_iff_transcendental.mpr hq
  have hr' := algebraicIndependent_iff_transcendental.mpr (transcendental_C_add_X_sq r₀)
  let e : Fin 2 → Fin 1 ⊕ Fin 1 := ![Sum.inr 0, Sum.inl 0]
  have he : Function.Injective e := by decide
  convert (hq'.sumElim_comp hr').comp e he using 1
  funext i
  fin_cases i <;> rfl
theorem algebraicIndependent_mapped_fold_center {q₀ : K} (hq : Transcendental k q₀) (r₀ : K)
    (j : K⟦X⟧ →ₐ[k] Ω) (hj : Function.Injective j) :
    AlgebraicIndependent k ![j (C q₀), j (C r₀ + X ^ 2)] := by
  convert (algebraicIndependent_fold_center hq r₀).map' hj using 1
  funext i
  fin_cases i <;> rfl
theorem exists_adjoin_placement {ι : Type*} {v : ι → E} {w : ι → Ω}
    (hv : AlgebraicIndependent k v) (hw : AlgebraicIndependent k w) :
    ∃ f : IntermediateField.adjoin k (Set.range v) →ₐ[k] Ω,
      ∀ i, f ⟨v i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩ = w i := by
  let e := hv.aevalEquivField.symm.trans hw.aevalEquivField
  refine ⟨(IntermediateField.val _).comp e.toAlgHom, fun i => ?_⟩
  let t := algebraMap (MvPolynomial ι k) (FractionRing (MvPolynomial ι k)) (MvPolynomial.X i)
  have hvX : hv.aevalEquivField t = ⟨v i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩ :=
    Subtype.ext ((hv.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X v i))
  rw [← hvX]
  change (hw.aevalEquivField (hv.aevalEquivField.symm (hv.aevalEquivField t)) : Ω) = w i
  rw [AlgEquiv.symm_apply_apply]
  exact (hw.aevalEquivField_algebraMap_apply_coe _).trans (MvPolynomial.aeval_X w i)
section ClosedTarget
variable [IsAlgClosed Ω]
theorem exists_center_placement_for_data {x y : E} (hi : AlgebraicIndependent k ![x, y])
    (s : Set E) (hs : ∀ z ∈ s, IsAlgebraic (IntermediateField.adjoin k (Set.range ![x, y])) z)
    {q₀ : K} (hq : Transcendental k q₀) (r₀ : K) (j : K⟦X⟧ →ₐ[k] Ω) (hj : Function.Injective j) :
    ∃ (D : IntermediateField k E) (hx : x ∈ D) (hy : y ∈ D) (σ : D →ₐ[k] Ω),
      s ⊆ D ∧ σ ⟨x, hx⟩ = j (C q₀) ∧ σ ⟨y, hy⟩ = j (C r₀ + X ^ 2) := by
  let B := IntermediateField.adjoin k (Set.range ![x, y])
  let D := algebraicClosure B E
  obtain ⟨f, hf⟩ := exists_adjoin_placement hi (algebraicIndependent_mapped_fold_center hq r₀ j hj)
  obtain ⟨σ, hσ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (E := D) f
  have hx : x ∈ B := IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hy : y ∈ B := IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
  refine ⟨D.restrictScalars k, D.algebraMap_mem (⟨x, hx⟩ : B), D.algebraMap_mem (⟨y, hy⟩ : B), σ,
    fun z hz => mem_algebraicClosure_iff.mpr (hs z hz), ?_, ?_⟩
  · exact (AlgHom.congr_fun hσ _).trans (hf 0)
  · exact (AlgHom.congr_fun hσ _).trans (hf 1)
end ClosedTarget
section FractionTarget
variable [Algebra (FractionRing K⟦X⟧) Ω] [IsScalarTower k (FractionRing K⟦X⟧) Ω]
variable (k K Ω) in
noncomputable def foldSeriesHom : K⟦X⟧ →ₐ[k] Ω :=
  (IsScalarTower.toAlgHom k (FractionRing K⟦X⟧) Ω).comp
    (IsScalarTower.toAlgHom k K⟦X⟧ (FractionRing K⟦X⟧))
theorem foldSeriesHom_injective : Function.Injective (foldSeriesHom k K Ω) :=
  (algebraMap (FractionRing K⟦X⟧) Ω).injective.comp (IsFractionRing.injective _ _)
variable [IsAlgClosed Ω]
end FractionTarget
end Erdos104.ClineFold
