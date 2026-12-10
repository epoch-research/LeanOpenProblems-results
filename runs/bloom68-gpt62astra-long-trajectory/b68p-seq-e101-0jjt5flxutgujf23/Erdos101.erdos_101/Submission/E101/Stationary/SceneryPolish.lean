import Submission.E101.Stationary.SceneryWeak

/-! # Joint weak convergence in the caller's Polish base topology -/
namespace E101.Stationary.Scenery
open MeasureTheory ProbabilityTheory Topology TopologicalSpace Filter Function Set
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory
noncomputable section
variable {X K A J : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [AddAction Site X] [MeasurableConstVAdd Site X]
  [TopologicalSpace K] [MetrizableSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [Nonempty K]
  [TopologicalSpace A] [MetrizableSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- The same extraction gives ordinary joint weak convergence on the given
Polish product *and* passage for the prescribed (possibly unbounded and
discontinuous-in-base) list. A Hilbert-cube embedding supplies extra tests;
no continuity of the rerootings or compactness of this base is assumed. -/
theorem exists_frozen_polish [Countable J] (μ : Measure X) [IsProbabilityMeasure μ] [ErgodicVAdd Site X μ]
    (T : Cocycle X K) (a : C(Plane,A)) (F : J → X → C(A × K,ℝ)) (hF : ∀ i, Integrable (F i) μ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : ∀ᵐ x ∂μ, ∀ seed : ℕ → K,
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ κ : Kernel Plane (X × K), IsMarkovKernel κ ∧ StationaryOver κ μ T ∧
      JointConverges R (fun n => T.frozen x (seed n)) s κ ∧ Passes R (fun n => T.frozen x (seed n)) s κ a F := by
  let := metrizableSpaceMetric X
  let Cube := ℕ → unitInterval
  obtain ⟨e,he⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  obtain ⟨c,hc⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := Plane)
  let B := Cube × (Cube × K)
  let E : Plane × (X × K) → B := Prod.map c (Prod.map e id)
  have hE : IsEmbedding E := hc.prodMap (he.prodMap .id)
  let tag : C(Plane,A × Cube) := ⟨fun q => (a q,c q), a.continuous.prodMk hc.continuous⟩
  let π : C((A × Cube) × K,A × K) := ⟨fun z => (z.1.1,z.2), continuous_fst.fst.prodMk continuous_snd⟩
  let ff i x := (F i x).comp π
  have hff i : Integrable (ff i) μ := by
    apply (hF i).norm.mono'
    · exact ContinuousMap.continuous_comp'.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.prodMk (hF i).aestronglyMeasurable)
    · exact ae_of_all _ fun x => ((ff i x).norm_le (norm_nonneg _)).mpr fun z => (F i x).norm_coe_le_norm _
  let d : Option ℕ → C(B,ℝ) := fun i => i.elim (ContinuousMap.const _ 1) (denseSeq C(B,ℝ))
  let probe i (x : X) : C((A × Cube) × K,ℝ) := ⟨fun z => d i (z.1.2,e x,z.2), by fun_prop⟩
  have : Nonempty A := ⟨a 0⟩
  have hi i : Integrable (probe i) μ := by
    refine integrable_test_of_envelope _ (fun z => (d i).measurable.comp (measurable_const.prodMk
      (he.continuous.measurable.prodMk measurable_const))) (integrable_const ‖d i‖) (ae_of_all _ fun _ _ => (d i).norm_coe_le_norm _)
  let L := Sum.elim ff probe
  have hL j : Integrable (L j) μ := by cases j with | inl i => exact hff i | inr i => exact hi i
  filter_upwards [exists_frozen_scenery μ T tag L hL hR] with x hx seed
  obtain ⟨s,hs,κ,hκ,hinv,H⟩ := hx seed
  let z n := T.frozen x (seed n)
  have : Nonempty X := ⟨x⟩
  refine ⟨s,hs,κ,hκ,hinv,?_,fun W i => H W (.inl i)⟩
  intro W g f
  let P n : FiniteMeasure (Plane × (X × K)) := ⟨jointLaw W (R (s n)) 0 (z (s n)), inferInstance⟩
  let p : FiniteMeasure (Plane × (X × K)) := ⟨localLaw κ W,inferInstance⟩
  have hmass := H W (.inr none)
  change Tendsto (fun n => ∫ _, (1:ℝ) ∂(P n : Measure (Plane × (X × K)))) atTop (𝓝 (∫ _, (1:ℝ) ∂(p : Measure (Plane × (X × K))))) at hmass
  have ht : Tendsto P atTop (𝓝 p) := weak_of_embed_dense E hE P p (NNReal.tendsto_coe.mp (by
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] using hmass))
    (fun j => H W (.inr (some j)))
  have hf := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
  have hd := tendsto_joint_shift_sub (hR.comp hs.tendsto_atTop) (z ∘ s) W g f f.measurable f.norm_coe_le_norm
  change Tendsto (fun n => ∫ v, f v ∂jointLaw W (R (s n)) 0 (z (s n))) atTop (𝓝 (∫ v, f v ∂localLaw κ W)) at hf
  simpa only [comp_apply, sub_add_cancel, zero_add] using hd.add hf

end
end E101.Stationary.Scenery
