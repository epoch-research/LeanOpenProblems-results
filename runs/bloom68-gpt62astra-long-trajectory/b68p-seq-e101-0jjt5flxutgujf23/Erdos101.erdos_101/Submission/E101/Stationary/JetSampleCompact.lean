import Submission.E101.Stationary.CrossWeakTools

/-! # Compact extensions of **varying** weakly convergent marginals

There is no pointwise compactness of the empirical conditional probabilities.
Apply Prokhorov to the joint laws. The countable product below is a product
of *spaces of laws*, not an independence assumption on the data.
-/
namespace E101.Stationary.JetSample
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory
noncomputable section

variable {X K : Type*} [MeasurableSpace X] [MeasurableSpace K]

private theorem mass_map {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (p : FiniteMeasure Y) {f : Y → Z} (hf : Measurable f) : (p.map f).mass = p.mass :=
  (p.map_apply hf MeasurableSet.univ).trans rfl

private theorem map_normalize_of_mass_ne_zero {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Y] [Nonempty Z] (p : FiniteMeasure Y) {f : Y → Z} (hf : Measurable f) (hp : p.mass ≠ 0) :
    p.normalize.map hf.aemeasurable = (p.map f).normalize := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((p.normalize : Measure Y).map f) = _
  rw [p.toMeasure_normalize_eq_of_nonzero (p.mass_nonzero_iff.mp hp), Measure.map_smul,
    (p.map f).toMeasure_normalize_eq_of_nonzero ((p.map f).mass_nonzero_iff.mp (by rwa [mass_map _ hf])), mass_map _ hf]
  rfl

/-- Finite-measure mapping theorem with discontinuities on a *limit*-null
set. The observed measures need not avoid that set. In the portmanteau
argument the closed envelope of a preimage adds no limiting mass. -/
theorem tendsto_map_of_ae_continuousAt [TopologicalSpace X] [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [TopologicalSpace K] [OpensMeasurableSpace K] {P : ℕ → FiniteMeasure X} {p : FiniteMeasure X}
    (h : Tendsto P atTop (𝓝 p)) {g : X → K} (hg : Measurable g) (hc : ∀ᵐ x ∂(p : Measure X), ContinuousAt g x) :
    Tendsto (fun n => (P n).map g) atTop (𝓝 (p.map g)) := by
  have hm : Tendsto (fun n => ((P n).map g).mass) atTop (𝓝 (p.map g).mass) := by
    simpa only [mass_map _ hg] using h.mass
  rcases eq_or_ne (p.map g) 0 with hz | nz
  · rw [hz] at hm ⊢; exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hm
  have hp : p.mass ≠ 0 := by simpa only [mass_map _ hg] using (p.map g).mass_nonzero_iff.mpr nz
  have : Nonempty X := ⟨(nonempty_of_measure_ne_zero ((p.null_iff_toMeasure_null univ).not.mp hp)).choose⟩
  have : Nonempty K := Nonempty.map g inferInstance
  have hn : ∀ᵐ x ∂(p.normalize : Measure X), ContinuousAt g x := by
    rw [p.toMeasure_normalize_eq_of_nonzero (p.mass_nonzero_iff.mp hp)]; exact Measure.ae_smul_measure hc _
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto nz).mp ⟨?_, hm⟩
  rw [← map_normalize_of_mass_ne_zero _ hg hp]
  suffices H : Tendsto (fun n => (P n).normalize.map hg.aemeasurable) atTop (𝓝 (p.normalize.map hg.aemeasurable)) by
    exact H.congr' ((h.mass.eventually_ne hp).mono fun n hn => map_normalize_of_mass_ne_zero _ hg hn)
  apply tendsto_of_forall_isClosed_limsup_le'; intro F hF
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hg hF.measurableSet]
  have e : closure (g ⁻¹' F) =ᵐ[(p.normalize : Measure X)] g ⁻¹' F := by
    filter_upwards [hn] with x hx
    apply propext; refine ⟨fun hcl => ?_, fun ht => subset_closure ht⟩
    exact hF.closure_subset_iff.mpr (image_preimage_subset g F) (mem_closure_image hx hcl)
  exact (limsup_le_limsup (Eventually.of_forall fun n => measure_mono (μ := ((P n).normalize : Measure X))
    (subset_closure (s := g ⁻¹' F)))).trans ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      (FiniteMeasure.tendsto_normalize_of_tendsto h (p.mass_nonzero_iff.mp hp)) isClosed_closure).trans_eq (measure_congr e))

variable [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
  [TopologicalSpace K] [CompactSpace K] [MetrizableSpace K] [BorelSpace K]

private theorem compact_normalized [Nonempty X] [Nonempty K]
    (P : ℕ → FiniteMeasure (X × K)) {m : FiniteMeasure X} (hm : m ≠ 0)
    (h : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 m)) :
    IsCompact (closure (range fun n => (P n).normalize)) := by
  let := upgradeIsCompletelyMetrizable X
  let p n := (P n).normalize
  let b n := (p n).map measurable_fst.aemeasurable
  have hb : Tendsto b atTop (𝓝 m.normalize) := by
    refine (FiniteMeasure.tendsto_normalize_of_tendsto h hm).congr' ?_
    filter_upwards [h.mass.eventually_ne (m.mass_nonzero_iff.mpr hm)] with n hn
    exact (map_normalize_of_mass_ne_zero (P n) measurable_fst (by rwa [mass_map _ measurable_fst] at hn)).symm
  have hc := hb.isCompact_insert_range.closure_of_subset (subset_insert m.normalize (range b))
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk _ IsTightMeasureSet.of_compactSpace
  apply (isTightMeasureSet_of_isCompact_closure hc).subset
  rintro _ ⟨_, ⟨_, ⟨n,rfl⟩,rfl⟩,rfl⟩
  exact ⟨b n, mem_range_self n, rfl⟩

/-- Simultaneous weak extraction on countably many finite windows, which can
have different Polish bases. Zero masses need neither normalization nor a
nonemptiness assumption on the code space. -/
theorem exists_joint_finite_subseq {I : Type*} [Countable I] {E : I → Type*}
    [∀ i, MeasurableSpace (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, PolishSpace (E i)]
    [∀ i, BorelSpace (E i)] [Nonempty K]
    (P : ∀ i, ℕ → FiniteMeasure (E i × K)) (m : ∀ i, FiniteMeasure (E i))
    (h : ∀ i, Tendsto (fun n => (P i n).map Prod.fst) atTop (𝓝 (m i))) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i, ∃ q : FiniteMeasure (E i × K),
      (q : Measure (E i × K)).fst = m i ∧ Tendsto (P i ∘ s) atTop (𝓝 q) := by
  let Pos := {i // m i ≠ 0}
  have (i : Pos) : Nonempty (E i) := ⟨(nonempty_of_measure_ne_zero
    (((m i).null_iff_toMeasure_null univ).not.mp ((m i).mass_nonzero_iff.mpr i.property))).choose⟩
  let Q n (i : Pos) := (P i.val n).normalize
  have hc := isCompact_pi_infinite (fun i : Pos => compact_normalized (P i.val) i.property (h i.val))
  obtain ⟨q,_,s,hs,hq⟩ := hc.tendsto_subseq (x := Q) (fun n i => subset_closure (mem_range_self n))
  refine ⟨s, hs, fun i => ?_⟩
  have hm : Tendsto (fun n => (P i (s n)).mass) atTop (𝓝 (m i).mass) := by
    simpa only [Function.comp_def, mass_map _ measurable_fst] using (h i).mass.comp hs.tendsto_atTop
  by_cases nz : m i = 0
  · refine ⟨0, by simp [nz, Measure.fst], FiniteMeasure.tendsto_zero_of_tendsto_zero_mass ?_⟩
    simpa only [Function.comp_def, nz, FiniteMeasure.zero_mass] using hm
  let j : Pos := ⟨i,nz⟩
  have : Nonempty (E i) := inferInstanceAs (Nonempty (E j.val))
  have hq' := ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp (hq.apply_nhds j)
  let r := (m i).mass • (q j).toFiniteMeasure
  have hr : Tendsto (P i ∘ s) atTop (𝓝 r) := by
    refine (hm.smul hq').congr fun n => ?_
    exact (P i (s n)).self_eq_mass_smul_normalize.symm
  exact ⟨r, congrArg FiniteMeasure.toMeasure (tendsto_nhds_unique
    (CrossWeakTools.tendsto_map hr continuous_fst measurable_fst) ((h i).comp hs.tendsto_atTop)), hr⟩

end
end E101.Stationary.JetSample
