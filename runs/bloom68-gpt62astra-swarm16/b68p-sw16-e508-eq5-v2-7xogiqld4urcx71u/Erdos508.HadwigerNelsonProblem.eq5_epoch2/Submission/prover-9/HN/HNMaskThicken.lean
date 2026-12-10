import Submission.HN.HNAngularTransfer

/-!
# Thickening a positive section of finitely many translated masks

Coordinate order is `(angle, time)`. The seed may have infinite Lebesgue
measure, and the masks need not have interior or be bounded.
-/

namespace HNMaskThicken

open MeasureTheory Set Filter HNAngularTransfer
open scoped ENNReal Topology symmDiff

/-- For a finite angle measure absolutely continuous with respect to Lebesgue
measure, the mass of the simultaneous section is continuous wherever each
phase is continuous. The parameter space needs no measurable structure. -/
theorem continuousAt_section_measureReal {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {μ : Measure ℝ} [IsFiniteMeasure μ] (hac : μ ≪ volume)
    {φ : ι → X → ℝ} {t₀ : X} (hc : ∀ i, ContinuousAt (φ i) t₀)
    {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) :
    ContinuousAt (fun t ↦ μ.real {s : ℝ | ∀ i, s + φ i t ∈ K i}) t₀ := by
  classical
  let _ := Fintype.ofFinite ι
  let F (t : X) (i : ι) := fiber id (K i) (φ i t)
  let M (t : X) := ⋂ i, F t i
  have hm (t : X) : MeasurableSet (M t) :=
    .iInter fun i ↦ measurableSet_fiber measurable_id (hK i) (φ i t)
  have he (t : X) : {s : ℝ | ∀ i, s + φ i t ∈ K i} = M t := by
    ext s
    simp [M, F, fiber, add_comm s]
  simp only [he]
  change Tendsto (fun t ↦ μ.real (M t)) (𝓝 t₀) (𝓝 (μ.real (M t₀)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hi (i : ι) : Tendsto (fun t ↦ μ.real (F t i ∆ F t₀ i)) (𝓝 t₀) (𝓝 0) := by
    have H := continuous_measureReal_fiber_symmDiff (g := (id : ℝ → ℝ)) measurable_id
      (by simpa using hac : μ.map id ≪ volume) (hK i)
      (measurableSet_fiber measurable_id (hK i) (φ i t₀))
    simpa [F, Function.comp_def] using (H.continuousAt.comp (hc i)).tendsto
  have hsum : Tendsto (fun t ↦ ∑ i, μ.real (F t i ∆ F t₀ i)) (𝓝 t₀) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ ↦ hi i)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun t ↦ ?_) hsum
  rw [Real.dist_eq]
  calc
    |μ.real (M t) - μ.real (M t₀)| ≤ μ.real (M t ∆ M t₀) :=
      abs_measureReal_sub_le_measureReal_symmDiff (hm t).nullMeasurableSet (hm t₀).nullMeasurableSet
    _ ≤ μ.real (⋃ i, F t i ∆ F t₀ i) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      have H : (⋃ i, (F t i)ᶜ) ∆ (⋃ i, (F t₀ i)ᶜ) ⊆ ⋃ i, (F t i)ᶜ ∆ (F t₀ i)ᶜ :=
        iSup_symmDiff_iSup_le
      simpa only [← compl_iInter, compl_symmDiff_compl, M] using H
    _ ≤ ∑ i, μ.real (F t i ∆ F t₀ i) := measureReal_iUnion_fintype_le _

/-- A positive angular section at time zero thickens to positive planar
Lebesgue measure in every right-hand interval `(0,r)`. -/
theorem thicken {ι : Type*} [Finite ι] {φ : ι → ℝ → ℝ}
    (hφ : ∀ i, Measurable (φ i)) (hc : ∀ i, ContinuousAt (φ i) 0)
    {K : ι → Set ℝ} (hK : ∀ i, MeasurableSet (K i)) {r : ℝ} (hr : 0 < r)
    (h : 0 < volume {s : ℝ | ∀ i, s + φ i 0 ∈ K i}) :
    0 < volume {q : ℝ × ℝ | q.2 ∈ Ioo 0 r ∧ ∀ i, q.1 + φ i q.2 ∈ K i} := by
  let M (t : ℝ) := {s : ℝ | ∀ i, s + φ i t ∈ K i}
  obtain ⟨μ, hμ, hvμ, hμv⟩ := exists_isFiniteMeasure_absolutelyContinuous (volume : Measure ℝ)
  have hp : 0 < μ.real (M 0) :=
    ENNReal.toReal_pos (fun hz ↦ h.ne' (hvμ hz)) (measure_ne_top _ _)
  have H := (continuousAt_section_measureReal hμv hc hK).tendsto.eventually_const_lt hp
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), volume (M t) ≠ 0 := by
    filter_upwards [H] with t ht hz
    exact ht.ne' ((congrArg ENNReal.toReal (hμv hz)).trans ENNReal.toReal_zero)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), volume (M t) ≠ 0 ∧ t ∈ Ioo 0 r :=
    (hne.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hr)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hE := measurableSet_maskEvent hφ hK
  rw [volume_time_maskEvent _ hφ hK, Measure.prod_apply_symm hE,
    setLIntegral_pos_iff (measurable_measure_prodMk_right hE)]
  exact ((Measure.measure_Ioo_pos volume).mpr hu).trans_le (measure_mono hsub)

end HNMaskThicken
