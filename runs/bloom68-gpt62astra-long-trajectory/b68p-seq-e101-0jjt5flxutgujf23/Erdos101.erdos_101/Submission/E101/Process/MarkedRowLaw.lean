import Submission.E101.Process.MarkedPairs
import Submission.E101.Analysis.FitLawDirac

/-! # Fitting-law input from the measured drawing

The only geometric feature input is normal affinity on true rows. The
caller can supply already reduced coordinates, or use `reducedRowLaw` to
compress to the joint essential span. No moment of the feature is required.
-/
namespace E101.Process.StaticMarks
open MeasureTheory Stationary FitLaw Set
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction Cell Ω] [MeasurableConstVAdd Cell Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {gap : ℝ} {X : Ω → Code}
  {A : Role → Type*} [∀ k, MeasurableSpace (A k)] (M : StaticMarks μ X A) (D : IsDrawing μ gap X)
  {b : ℕ}

/-- Normal affinity is asserted only on true rows at the origin, for the
actual four designated marks and their physical velocities. -/
def AffineOnRows (feature : ∀ k, A k → Coeff b) : Prop :=
  ∀ᵐ z ∂μ, (X z).live 0 = true → ∃ U V : Coeff b, ∀ k,
    feature k (M.code k z) = V - (X z).vel (0,k) • U

/-- An honest `FitLaw.RowLaw`: neither direction of absolute continuity,
nor independence of the four designated marks, is a client hypothesis. -/
abbrev rowLaw (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k))
    (span : EssentiallySpans (M.rho D) feature) (aff : M.AffineOnRows feature) : RowLaw Ω A b where
  σ := rowMeasure μ X
  μ := M.rho D
  code := M.code
  speed := M.speed
  feature := feature
  mCode := M.measurable_code
  mFeature := hm
  pair_ac i j h := M.pair_ac D i j h.ne
  single_ac := M.single_ac D
  spans := span
  transverse i j h := .of_forall fun ab => M.transverse i j h ab.1 ab.2
  affine := by
    apply (ae_restrict_iff' (measurableSet_liveEvent D.measurable 0)).mpr
    filter_upwards [aff,M.speed_eq] with z hz hs hl
    obtain ⟨u,v,h⟩ := hz hl
    exact ⟨u,v,fun k => by rw [code,hs 0 k hl]; exact h k⟩

/-- Span of the supports of the actual role feature laws. In particular a
feature on a null set of marks cannot inflate the coordinate dimension. -/
def featureSpan (feature : ∀ k, A k → Coeff b) : Submodule ℝ (Coeff b) :=
  Submodule.span ℝ (⋃ k, ((M.rho D k).map (feature k)).support)

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
/-- Reduction does not lose any typical mark feature: it lies in the space
on which the coordinate readout is an equivalence. -/
theorem ae_mem_featureSpan (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k)) (k : Role) :
    ∀ᵐ a ∂M.rho D k, feature k a ∈ M.featureSpan D feature := by
  filter_upwards [ae_of_ae_map (hm k).aemeasurable (Measure.support_mem_ae (μ := (M.rho D k).map (feature k)))]
    with a ha using Submodule.subset_span (mem_iUnion.mpr ⟨k,ha⟩)

/-- A total linear coordinate readout. On the joint essential span it is a
linear equivalence; outside the span it is extended by a fixed projection. -/
def reduce (feature : ∀ k, A k → Coeff b) : Coeff b →ₗ[ℝ] Coeff (Module.finrank ℝ (M.featureSpan D feature)) :=
  let S := M.featureSpan D feature
  let c := S.exists_isCompl
  (Module.finBasis ℝ S).equivFun.toLinearMap.comp (S.projectionOnto c.choose c.choose_spec)

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem reduce_on_span (feature : ∀ k, A k → Coeff b) (x : M.featureSpan D feature) :
    M.reduce D feature x = (Module.finBasis ℝ (M.featureSpan D feature)).equivFun x := by
  simp [reduce,Submodule.projectionOnto_apply_left]

omit [MeasurableConstVAdd Cell Ω] [IsProbabilityMeasure μ] in
theorem essentiallySpans_reduce (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k)) :
    EssentiallySpans (M.rho D) (fun k a => M.reduce D feature (feature k a)) := by
  intro T ht
  let L := M.reduce D feature
  have sub : M.featureSpan D feature ≤ T.comap L := by
    apply Submodule.span_le.mpr; apply iUnion_subset; intro k
    apply Measure.support_subset_of_isClosed (T.comap L).closed_of_finiteDimensional
    exact (ae_map_iff (hm k).aemeasurable (T.comap L).closed_of_finiteDimensional.measurableSet).mpr (ht k)
  apply top_unique; intro y _
  obtain ⟨x,hx⟩ := (Module.finBasis ℝ (M.featureSpan D feature)).equivFun.surjective y
  rw [← hx, ← M.reduce_on_span D]; exact sub x.property

/-- Automatic reduction for a measurable finite-dimensional feature. The
same deterministic linear map is applied to the two row witnesses, so this
also works if the feature span has dimension zero. -/
abbrev reducedRowLaw (feature : ∀ k, A k → Coeff b) (hm : ∀ k, Measurable (feature k))
    (aff : M.AffineOnRows feature) : RowLaw Ω A (Module.finrank ℝ (M.featureSpan D feature)) :=
  M.rowLaw D (fun k a => M.reduce D feature (feature k a))
    (fun k => (M.reduce D feature).continuous_of_finiteDimensional.measurable.comp (hm k))
    (M.essentiallySpans_reduce D feature hm) (by
      filter_upwards [aff] with z hz hl
      obtain ⟨u,v,h⟩ := hz hl
      exact ⟨M.reduce D feature u,M.reduce D feature v,fun k => by rw [h k,map_sub,map_smul]⟩)

end
end E101.Process.StaticMarks
