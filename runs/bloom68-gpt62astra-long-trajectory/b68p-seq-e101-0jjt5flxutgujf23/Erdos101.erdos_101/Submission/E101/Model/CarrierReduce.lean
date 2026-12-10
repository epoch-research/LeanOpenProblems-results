import Submission.E101.Model.CarrierSpan

/-! # Deterministic readback from the compressed chart -/
namespace E101.Process.StaticMarks
open FitLaw MeasureTheory Module Set
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] {μ : Measure Ω} {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ} (φ : ∀ i, A i → Coeff b)

abbrev reducedDim := finrank ℝ (M.featureSpan D φ)
abbrev reducedFeature (i : Role) (a : A i) : Coeff (M.reducedDim D φ) := M.reduce D φ (φ i a)

/-- The inverse of `reduce` on the common span, followed by its inclusion
in the original coordinates. No extension on exceptional marks is inverted. -/
def recover : Coeff (M.reducedDim D φ) →ₗ[ℝ] Coeff b :=
  let S := M.featureSpan D φ
  S.subtype.comp (finBasis ℝ S).equivFun.symm.toLinearMap

theorem recover_mem (y : Coeff (M.reducedDim D φ)) : M.recover D φ y ∈ M.featureSpan D φ :=
  ((finBasis ℝ (M.featureSpan D φ)).equivFun.symm y).property

theorem recover_reduce {x : Coeff b} (hx : x ∈ M.featureSpan D φ) : M.recover D φ (M.reduce D φ x) = x := by
  let w : M.featureSpan D φ := ⟨x,hx⟩
  change (((finBasis ℝ (M.featureSpan D φ)).equivFun.symm (M.reduce D φ w) : M.featureSpan D φ) : Coeff b) = x
  rw [M.reduce_on_span D φ w,LinearEquiv.symm_apply_apply]

theorem reduce_recover (y : Coeff (M.reducedDim D φ)) : M.reduce D φ (M.recover D φ y) = y :=
  (M.reduce_on_span D φ ((finBasis ℝ (M.featureSpan D φ)).equivFun.symm y)).trans (LinearEquiv.apply_symm_apply ..)

theorem map_reduce_featureSpan : (M.featureSpan D φ).map (M.reduce D φ) = ⊤ :=
  top_unique fun y _ => ⟨_,M.recover_mem D φ y,M.reduce_recover D φ y⟩

theorem measurable_reducedFeature (mφ : ∀ i, Measurable (φ i)) (i : Role) : Measurable (M.reducedFeature D φ i) :=
  (M.reduce D φ).continuous_of_finiteDimensional.measurable.comp (mφ i)

theorem continuous_reducedFeature [∀ i, TopologicalSpace (A i)] (cφ : ∀ i, Continuous (φ i)) (i : Role) :
    Continuous (M.reducedFeature D φ i) := (M.reduce D φ).continuous_of_finiteDimensional.comp (cφ i)

theorem AffineOnRows.linearMap {c : ℕ} {φ : ∀ i, A i → Coeff b} {M : StaticMarks μ X A}
    (h : M.AffineOnRows φ) (L : Coeff b →ₗ[ℝ] Coeff c) : M.AffineOnRows (fun i a => L (φ i a)) := by
  filter_upwards [h] with z hz hl
  obtain ⟨u,v,h⟩ := hz hl
  exact ⟨L u,L v, fun k => by rw [h k,map_sub,map_smul]⟩

/-- In particular the carriers sent through the compression are the actual
support-spans of the reduced feature laws, not just spaces containing them. -/
theorem roleSpan_map (mφ : ∀ i, Measurable (φ i)) {d : ℕ} (L : Coeff b →ₗ[ℝ] Coeff d) (i : Role) :
    M.roleSpan D (fun k a => L (φ k a)) i = (M.roleSpan D φ i).map L := by
  let ψ k (a : A k) := L (φ k a)
  have mψ k : Measurable (ψ k) := L.continuous_of_finiteDimensional.measurable.comp (mφ k)
  apply le_antisymm
  · apply (M.roleSpan_le_iff D ψ mψ i _).mpr
    exact (M.ae_mem_roleSpan D φ mφ i).mono fun a ha => ⟨φ i a,ha,rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    exact (M.roleSpan_le_iff D φ mφ i _).mpr (M.ae_mem_roleSpan D ψ mψ i)

theorem affine_reducedFeature (aff : M.AffineOnRows φ) : M.AffineOnRows (M.reducedFeature D φ) :=
  aff.linearMap (M.reduce D φ)

theorem ae_recover_feature (mφ : ∀ i, Measurable (φ i)) (i : Role) :
    ∀ᵐ a ∂M.rho D i, M.recover D φ (M.reducedFeature D φ i a) = φ i a :=
  (M.ae_mem_featureSpan D φ mφ i).mono fun _ h => M.recover_reduce D φ h

/-- On one conull event this *same* deterministic linear map reads every
old coordinate on every used flag. There is no claim on dead padding. -/
theorem ae_recover_used [MeasurableConstVAdd Cell Ω] (mφ : ∀ i, Measurable (φ i)) :
    ∀ᵐ z ∂μ, ∀ (p : Cell) (i : Role), (X z).live p = true →
      M.recover D φ (M.reducedFeature D φ i (M.mark z p i)) = φ i (M.mark z p i) := by
  have h i := (M.ae_mem_iff_used D i ((M.featureSpan D φ).closed_of_finiteDimensional.measurableSet.preimage (mφ i))).mp
    (M.ae_mem_featureSpan D φ mφ i)
  filter_upwards [ae_all_iff.mpr h] with z hz p i hl using M.recover_reduce D φ (hz i p hl)

end
end E101.Process.StaticMarks
