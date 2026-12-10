import Submission.E101.Model.CarrierCodes
import Submission.E101.Model.CarrierPoly

/-! # Exact restriction of a gauge to the new code support

`f` below is the old flag feature, possibly read on a factor of the current
base. Both `off` and `vel` are unchanged by the mask. The coefficient map
is deterministic; the equality of profiles is simultaneous in the sample.
-/
namespace E101.Model
open Process Stationary MeasureTheory E101.Gauge E101.Bundle Motion Set Matrix
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {D : IsDrawing μ gap X}
  {A : Role → Type*} [∀ i, MeasurableSpace (A i)] {b d : ℕ}

/-- Unbundled old chart: `C` is the old joint speed/feature code support;
the old features need not span. `L` reads old features from new ones. -/
structure GaugeTransfer (H : RowMask D) {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d}
    (T : GaugeSetup H.drawing N ψ) (C : Set (ℝ × Coeff b)) (f : Ω → Flag → Coeff b)
    (L : Coeff d →ₗ[ℝ] Coeff b) : Prop where
  codes : ∀ c ∈ T.codes, (c.1,L c.2) ∈ C
  profiles : ∀ᵐ z ∂μ, ∀ P : QPoly b,
    profileMap (H.Y z).off (H.Y z).vel (GaugeSetup.paddedFeature N ψ z) (QPoly.pullFeature L P) =
    cut (H.bits z) (profileMap (X z).off (X z).vel (f z) P)

namespace GaugeTransfer
variable {H : RowMask D} {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d} {T : GaugeSetup H.drawing N ψ}
  {C : Set (ℝ × Coeff b)} {f : Ω → Flag → Coeff b} {L : Coeff d →ₗ[ℝ] Coeff b} (G : GaugeTransfer H T C f L)

/-- Coefficient pullback restricted to the two deterministic symbol spaces. -/
def onSymbol : QPoly.symbolSpace C →ₗ[ℝ] T.E :=
  ((QPoly.pullFeature L).domRestrict (QPoly.symbolSpace C)).codRestrict T.E fun P c hc =>
    (QPoly.symbol_pullFeature L P.val ..).trans (P.property _ (G.codes c hc))

theorem ae_subst : ∀ᵐ z ∂μ, ∀ P : QPoly.symbolSpace C,
    T.subst z (G.onSymbol P) = cut (H.bits z) (profileMap (X z).off (X z).vel (f z) P.val) :=
  G.profiles.mono fun _ h P => h P.val

include G in
/-- The image of the *entire* old gauge, even if its rank drops. -/
theorem ae_cut_le : ∀ᵐ z ∂μ,
    ((QPoly.symbolSpace C).map (profileMap (X z).off (X z).vel (f z))).map (cut (H.bits z)) ≤ T.gens.space z := by
  filter_upwards [G.ae_subst] with z hz
  rw [T.gens_space]; rintro _ ⟨_,⟨P,hP,rfl⟩,rfl⟩
  exact ⟨_,hz ⟨P,hP⟩⟩

end GaugeTransfer

namespace RowMask
variable (H : RowMask D)

/-- A readback on used flags suffices: the inverse image of a closed code set
under `(v,x) ↦ (v,L x)` is closed. In particular we don't substitute at an
exceptional mark outside the support, or assume a typical row has a product law. -/
theorem gaugeTransfer {N : StaticMarks μ H.Y A} {ψ : ∀ i, A i → Coeff d} (T : GaugeSetup H.drawing N ψ)
    {C : Set (ℝ × Coeff b)} (hc : IsClosed C) (f : Ω → Flag → Coeff b) (L : Coeff d →ₗ[ℝ] Coeff b)
    (used : ∀ᵐ z ∂μ, ∀ p i, (H.Y z).live p = true → ((X z).vel (p,i),f z (p,i)) ∈ C)
    (read : ∀ᵐ z ∂μ, ∀ p i, (H.Y z).live p = true → L (ψ i (N.mark z p i)) = f z (p,i)) :
    GaugeTransfer H T C f L := by
  constructor
  · let g (c : ℝ × Coeff d) := (c.1,L c.2)
    have hg : Continuous g := continuous_fst.prodMk (L.continuous_of_finiteDimensional.comp continuous_snd)
    apply (N.featureCodes_subset_iff H.drawing ψ T.meas (hc.preimage hg)).mpr
    filter_upwards [used,read] with z hu hr p i hl
    change ((X z).vel (p,i), L (ψ i (N.mark z p i))) ∈ C
    rw [hr p i hl]; exact hu p i hl
  · filter_upwards [read,H.live] with z hr hb P
    have eq : L ∘ GaugeSetup.paddedFeature N ψ z = fun i : Flag => if H.bits z i.1 then f z i else 0 := by
      funext ⟨p,i⟩; by_cases h : H.bits z p = true
      · have hl := Code.mask_live_iff.mpr ⟨h,hb p h⟩
        simpa only [Function.comp_apply,GaugeSetup.paddedFeature,hl,if_true,h] using! hr p i hl
      · simp [GaugeSetup.paddedFeature,Y,h]
    rw [profileMap_pullFeature,eq]; exact profileMap_cut (X z) (H.bits z) (f z) P

variable (M : StaticMarks μ X A) {n : ℕ} (φ : ∀ i, A i → Coeff n) (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ)

/-- Also works for an *augmented* input list: `J` may project away its new
coordinates. The old polynomial law and old flags can be on a factor. -/
theorem transfer_recovered {C : Set (ℝ × Coeff b)} (hc : IsClosed C) (f : Ω → Flag → Coeff b) (J : Coeff n →ₗ[ℝ] Coeff b)
    (used : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → ((X z).vel (p,i),f z (p,i)) ∈ C)
    (read : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → J (φ i (M.mark z p i)) = f z (p,i)) :
    GaugeTransfer H (H.setup M φ mφ aff) C f (J.comp ((H.marks M).recover H.drawing φ)) := by
  apply H.gaugeTransfer _ hc
  · exact used.mono fun z hz p i hl => hz p i (Code.mask_live_iff.mp hl).2
  · filter_upwards [(H.marks M).ae_recover_used H.drawing φ mφ,read] with z recov hr p i hl
    exact (congrArg J (recov p i hl)).trans (hr p i (Code.mask_live_iff.mp hl).2)

/-- In particular compress an old chart directly, whether or not it already
spans. `GaugeTransfer.onSymbol` is the requested polynomial on the new support. -/
theorem restrictGauge : GaugeTransfer H (H.setup M φ mφ aff) (M.featureCodes D φ) (GaugeSetup.paddedFeature M φ)
    ((H.marks M).recover H.drawing φ) := by
  apply H.transfer_recovered M φ mφ aff (M.isClosed_featureCodes D φ) _ (LinearMap.id (R := ℝ))
  · filter_upwards [M.ae_used_codes D φ mφ] with z hz p i hl
    simpa [GaugeSetup.paddedFeature,hl] using! hz p i hl
  · exact .of_forall fun z p i hl => by simp [GaugeSetup.paddedFeature,hl]

/-- Inclusion in the notation of `Bundle.deficit_sum_cut_le`. -/
theorem cut_gauge_le (S : GaugeSetup D M φ) : ∀ᵐ z ∂μ,
    (S.gens.space z).map (cut (H.bits z)) ≤ (H.setup M φ S.meas S.affine).gens.space z := by
  filter_upwards [(H.restrictGauge M φ S.meas S.affine).ae_cut_le] with z hz
  rwa [S.gens_space,GaugeSetup.subst,LinearMap.range_domRestrict]

end RowMask
end
end E101.Model
