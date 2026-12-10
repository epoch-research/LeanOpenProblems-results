import Submission.E101.Model.CarrierGauge
import Submission.E101.Model.CarrierFeature

/-! # The strict gauge-enlargement inclusion after adjoining a channel

The mask is chosen *after* adjoining the new scalar. The pre-existing gauge
can live downstairs. Neither the old gauge nor the new vector is required
to keep its rank after `cut`.
-/
namespace E101.Model
open Process Stationary MeasureTheory E101.Gauge E101.Bundle Motion Set Matrix
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {D : IsDrawing μ gap X}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b : ℕ} {φ : ∀ i, A i → Coeff b} {M : StaticMarks μ X A}

theorem GaugeSetup.subst_const_k (S : GaugeSetup D M φ) (z : Ω) (i : Flag) (c : Coeff b) :
    S.subst z (GaugePoly.constMap S.codes c) (i,0) = GaugeSetup.paddedFeature M φ z i ⬝ᵥ c := by
  simp [QPoly.offset,QPoly.mk]

theorem GaugeSetup.subst_const_a (S : GaugeSetup D M φ) (z : Ω) (i : Flag) (c : Coeff b) :
    S.subst z (GaugePoly.constMap S.codes c) (i,1) = 0 := by simp [QPoly.slope,QPoly.wireL,QPoly.mk]

/-- A stationary parallel reading in input coordinate `j` is represented by
one *constant polynomial* in the compressed gauge. The witness is given in
coordinates, and the conclusion compares the two full padded profiles. -/
theorem RowMask.cut_coordinate (H : RowMask D) (M : StaticMarks μ X A) (φ : ∀ i, A i → Coeff b)
    (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) (j : Fin b) (w : Ω → Profile)
    (slots : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true →
      w z ((p,i),0) = φ i (M.mark z p i) j ∧ w z ((p,i),1) = 0) :
    let T := H.setup M φ mφ aff
    let c := QPoly.pullCoeff ((H.marks M).recover H.drawing φ) (Pi.single j 1)
    ∀ᵐ z ∂μ, T.subst z (GaugePoly.constMap T.codes c) = cut (H.bits z) (w z) := by
  intro T c
  filter_upwards [H.live,(H.marks M).ae_recover_used H.drawing φ mφ,slots] with z live recov hw
  funext ⟨⟨p,i⟩,s⟩
  by_cases hb : H.bits z p = true
  · have hl := live p hb; have hk : (H.Y z).live p = true := Code.mask_live_iff.mpr ⟨hb,hl⟩
    have read := congrFun (recov p i hk) j
    rcases (show s = 0 ∨ s = 1 by decide +revert) with rfl|rfl
    · rw [T.subst_const_k]; simpa only [GaugeSetup.paddedFeature,hk,if_true,c,QPoly.dot_pullCoeff,
        dotProduct_single_one,cut,retain_apply,hb] using! read.trans (hw p i hl).1.symm
    · simp [T.subst_const_a,cut,hb,(hw p i hl).2]
  · have hk : (H.Y z).live p ≠ true := fun h => hb (Code.mask_live_iff.mp h).1
    fin_cases s <;> simp [T.subst_const_k,T.subst_const_a,GaugeSetup.paddedFeature,hk,cut,hb]

variable {Λ : Type*} [MeasurableSpace Λ] [AddAction Cell Λ] [MeasurableConstVAdd Cell Λ]
  {ν : Measure Λ} [IsProbabilityMeasure ν] {π : Λ → Ω}

/-- Handoff over a factor, including the identity factor. The old marks need
only agree on live flags. `w` is the actual parallel profile, not an extra
column assumed to be in the new gauge. The last conclusion is the inclusion
needed by `Bundle.deficit_lt_after_adjoin_cut`. -/
theorem exists_augmented_carriers (S : GaugeSetup D M φ) (hπ : Measure.QuasiMeasurePreserving π ν μ)
    (D' : IsDrawing ν gap (X ∘ π)) (N : StaticMarks ν (X ∘ π) (fun i => A i × ℝ)) (w : Λ → Profile)
    (old : ∀ᵐ z ∂ν, ∀ p i, (X (π z)).live p = true → (N.mark z p i).1 = M.mark (π z) p i)
    (fresh : ∀ᵐ z ∂ν, (X (π z)).live 0 = true → ∃ B A : ℝ, ∀ i, (N.code i z).2 = B + A*(X (π z)).vel (0,i))
    (slots : ∀ᵐ z ∂ν, ∀ p i, (X (π z)).live p = true → w z ((p,i),0) = (N.mark z p i).2 ∧ w z ((p,i),1) = 0) :
    ∃ aff : N.AffineOnRows (appendFeature φ), ∃ H : RowMask D',
      let T := H.setup N (appendFeature φ) (measurable_appendFeature φ S.meas) aff
      Nonempty (PureCarriers T.law) ∧
      GaugeTransfer H T S.codes (fun z => GaugeSetup.paddedFeature M φ (π z))
        ((oldCoords b).comp ((H.marks N).recover H.drawing (appendFeature φ))) ∧
      ∀ᵐ z ∂ν, ((S.gens.space (π z) ⊔ ℝ ∙ w z).map (cut (H.bits z))) ≤ T.gens.space z := by
  have ao : N.AffineOnRows (fun i a => φ i a.1) := by
    filter_upwards [hπ.ae S.affine,old] with z ha ho hl
    obtain ⟨u,v,h⟩ := ha hl
    exact ⟨u,v,fun i => (congrArg (φ i) (ho 0 i hl)).trans (h i)⟩
  have aff := affine_appendFeature φ N ao fresh
  let m := measurable_appendFeature φ S.meas
  obtain ⟨H,pure⟩ := exists_pureCarriers D' N _ m aff
  let T := H.setup N _ m aff
  let f z := GaugeSetup.paddedFeature M φ (π z)
  have tr := H.transfer_recovered N _ m aff (C := S.codes) (M.isClosed_featureCodes D φ) f (oldCoords b)
    ((hπ.ae S.ae_codes).mono fun z hz p i hl => hz (p,i) hl)
    (old.mono fun z ho p i hl => by
      change (X (π z)).live p = true at hl
      simp [f,GaugeSetup.paddedFeature,hl,ho p i hl])
  refine ⟨aff,H,pure,tr,?_⟩
  filter_upwards [tr.ae_cut_le,H.cut_coordinate N _ m aff 0 w slots] with z hold hw
  rw [Submodule.map_sup]; apply sup_le
  · rwa [S.gens_space,GaugeSetup.subst,LinearMap.range_domRestrict]
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem,T.gens_space]
    exact ⟨_,hw⟩

end
end E101.Model
