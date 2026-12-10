import Submission.E101.Stationary.SceneryMarked

/-! # Local restrictions of the global scenery law and their marginals -/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {Y X K : Type*} [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace K]

/-- The limiting area law on the whole plane (infinite total mass). -/
def globalLaw (κ : Kernel Plane Y) := (volume : Measure Plane) ⊗ₘ κ

@[simp] theorem fst_globalLaw (κ : Kernel Plane Y) [IsMarkovKernel κ] : (globalLaw κ).fst = volume :=
  Measure.fst_compProd _ _

instance (κ : Kernel Plane Y) [IsMarkovKernel κ] : SigmaFinite (globalLaw κ) :=
  (show MeasurePreserving Prod.fst (globalLaw κ) volume from ⟨measurable_fst, fst_globalLaw κ⟩).sigmaFinite

@[simp] theorem fst_localLaw (κ : Kernel Plane Y) [IsMarkovKernel κ] (W : Window) :
    (localLaw κ W).fst = volume.restrict W.region := Measure.fst_compProd _ _

/-- Exact restriction, not just consistency of scalar limits. -/
theorem restrict_globalLaw (κ : Kernel Plane Y) [IsMarkovKernel κ] (W : Window) :
    (globalLaw κ).restrict (Prod.fst ⁻¹' W.region) = localLaw κ W := by
  have hw : MeasurableSet W.region := measurableSet_rect ..
  ext s hs
  rw [globalLaw, localLaw, Measure.restrict_apply hs, Measure.compProd_apply (hs.inter (hw.preimage measurable_fst)),
    Measure.compProd_apply hs, ← lintegral_indicator hw]
  apply lintegral_congr; intro q
  by_cases hq : q ∈ W.region
  · rw [indicator_of_mem hq]; congr 1; ext y; exact and_iff_left hq
  · rw [indicator_of_notMem hq, show Prod.mk q ⁻¹' (s ∩ Prod.fst ⁻¹' W.region) = ∅ from by ext y; simp [hq]]
    exact measure_empty

/-- Projecting off the mark gives precisely `dq × μ`. This does *not* make
the mark independent of the base. The result also applies to every window. -/
theorem spatial_base_law (κ : Kernel Plane (X × K)) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ᵐ q ∂volume, (κ q).fst = μ) (v : Measure Plane) [SFinite v] (hv : v ≪ volume) :
    (v ⊗ₘ κ).map (Prod.map id Prod.fst) = v.prod μ := by
  rw [← Measure.compProd_map measurable_fst, ← Measure.compProd_const]
  apply Measure.compProd_congr
  filter_upwards [hv.ae_le hm] with q hq
  exact (Kernel.map_apply κ measurable_fst q).trans hq

/-- An L¹ majorant on the microscopic base is also a genuine integrability
bound for readings in the limiting window law. -/
theorem integrable_local_reading (κ : Kernel Plane (X × K)) [IsMarkovKernel κ] (μ : Measure X) [IsProbabilityMeasure μ]
    (hm : ∀ᵐ q ∂volume, (κ q).fst = μ) (W : Window) {f : Plane × (X × K) → ℝ} (hf : Measurable f)
    {b : X → ℝ} (hb : Integrable b μ) (hbd : ∀ᵐ x ∂μ, ∀ q c, ‖f (q,x,c)‖ ≤ b x) :
    Integrable f (localLaw κ W) := by
  let v := (volume : Measure Plane).restrict W.region
  have : IsFiniteMeasure v := inferInstanceAs (IsFiniteMeasure (volume.restrict W.region))
  have hπ : MeasurePreserving (Prod.map id (@Prod.fst X K)) (localLaw κ W) (v.prod μ) :=
    ⟨measurable_id.prodMap measurable_fst, spatial_base_law κ μ hm v Measure.restrict_le_self.absolutelyContinuous⟩
  have h₂ : (v.prod μ).snd = volume W.region • μ := by
    ext s hs; rw [Measure.snd_apply hs, ← univ_prod, Measure.prod_prod, Measure.smul_apply, smul_eq_mul]; simp only [v, Measure.restrict_apply_univ]
  have hpr : MeasurePreserving (fun z : Plane × (X × K) => z.2.1) (localLaw κ W) (volume W.region • μ) :=
    (show MeasurePreserving Prod.snd (v.prod μ) (volume W.region • μ) from ⟨measurable_snd,h₂⟩).comp hπ
  have he : ∀ᵐ x ∂volume W.region • μ, ∀ q c, ‖f (q,x,c)‖ ≤ b x := Measure.ae_smul_measure hbd _
  apply (hpr.integrable_comp_of_integrable (hb.smul_measure (ε := ℝ) (finite_rect ..).ne)).mono' hf.aestronglyMeasurable
  filter_upwards [hpr.quasiMeasurePreserving.tendsto_ae he] with z hz using hz z.1 z.2.2

end
end E101.Stationary.Scenery
