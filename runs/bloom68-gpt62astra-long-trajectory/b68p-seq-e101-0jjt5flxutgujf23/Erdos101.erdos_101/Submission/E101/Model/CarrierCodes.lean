import Submission.E101.Model.CarrierPure
import Submission.E101.Model.GaugeChartGeometry

/-! # Code supports, before and after carrier reduction -/
namespace E101.Process.StaticMarks
open MeasureTheory Set E101.Gauge
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}
  {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  (M : StaticMarks μ X A) (D : IsDrawing μ gap X) {b : ℕ} (φ : ∀ i, A i → Vec b)

/-- `Gauge.codeSupport` without requiring the old features to span. -/
def featureCodes : Set (ℝ × Vec b) := ⋃ i, ((M.rho D i).map fun a => (M.speed i a,φ i a)).support

/-- Closedness in speed/feature coordinates detects the deterministic support
from the used flags. No topology on the mark types and no spanning assumption. -/
theorem featureCodes_subset_iff (mφ : ∀ i, Measurable (φ i)) {C : Set (ℝ × Vec b)} (hc : IsClosed C) :
    M.featureCodes D φ ⊆ C ↔ ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true → ((X z).vel (p,i),φ i (M.mark z p i)) ∈ C := by
  let f i (a : A i) := (M.speed i a,φ i a)
  have mf i : Measurable (f i) := (M.measurable_speed i).prodMk (mφ i)
  have e i : ((M.rho D i).map (f i)).support ⊆ C ↔ ∀ᵐ a ∂M.rho D i, f i a ∈ C := by
    refine ⟨fun sub => (ae_of_ae_map (mf i).aemeasurable Measure.support_mem_ae).mono fun _ h => sub h,
      fun h => Measure.support_subset_of_isClosed hc ?_⟩
    exact (ae_map_iff (mf i).aemeasurable hc.measurableSet).mpr h
  constructor
  · intro h
    have used i := (M.ae_mem_iff_used D i (hc.measurableSet.preimage (mf i))).mp
      ((e i).mp ((subset_iUnion _ i).trans h))
    filter_upwards [ae_all_iff.mpr used,M.speed_eq] with z hu hs p i hl
    rw [← hs p i hl]; exact hu i p hl
  · intro used; apply iUnion_subset; intro i; apply (e i).mpr
    apply (M.ae_mem_iff_used D i (hc.measurableSet.preimage (mf i))).mpr
    filter_upwards [used,M.speed_eq] with z hu hs p hl
    simpa only [mem_preimage,f,hs p i hl] using! hu p i hl

omit [MeasurableConstVAdd Cell Ω] in
theorem isClosed_featureCodes : IsClosed (M.featureCodes D φ) := isClosed_iUnion_of_finite fun _ => Measure.isClosed_support

theorem ae_used_codes (mφ : ∀ i, Measurable (φ i)) : ∀ᵐ z ∂μ, ∀ p i, (X z).live p = true →
    ((X z).vel (p,i),φ i (M.mark z p i)) ∈ M.featureCodes D φ :=
  (M.featureCodes_subset_iff D φ mφ (M.isClosed_featureCodes D φ)).mp Subset.rfl

end
end E101.Process.StaticMarks

namespace E101.Model.RowMask
open MeasureTheory Process
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code} {A : Role → Type*} [∀ i, MeasurableSpace (A i)]
  {D : IsDrawing μ gap X} (H : RowMask D) (M : StaticMarks μ X A) {b : ℕ} (φ : ∀ i, A i → Coeff b)

/-- A gauge setup for *exactly* the features of the masked `reducedRowLaw`. -/
abbrev setup (mφ : ∀ i, Measurable (φ i)) (aff : M.AffineOnRows φ) :
    GaugeSetup H.drawing (H.marks M) ((H.marks M).reducedFeature H.drawing φ) :=
  ⟨(H.marks M).measurable_reducedFeature H.drawing φ mφ,(H.marks M).essentiallySpans_reduce H.drawing φ mφ,
   (H.marks M).affine_reducedFeature H.drawing φ (H.affine M aff)⟩

end
end E101.Model.RowMask
