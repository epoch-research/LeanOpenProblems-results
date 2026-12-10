import Submission.E101.Stationary.CrossJacobian
import Submission.E101.Stationary.CrossWeakTools

/-! # Local weak limit on spatial continuity windows

There is one deterministic extraction for both offset factors and **all** the
windows and continuous tests below. The clipped measures in the proof are
auxiliary: the observation in the conclusion uses the actual whole wires.
-/

namespace E101.Stationary
open MeasureTheory Set Filter TopologicalSpace ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

/-- A bounded Lebesgue continuity window, with its actual endpoint convention. -/
structure CrossWindow (U : Set CrossPlane) : Prop where
  measurableSet : MeasurableSet U
  bounded : ∃ D : ℝ, ∀ q ∈ U, |q.1| + |q.2| < D
  null_frontier : volume (frontier U) = 0

instance instSFiniteEmpiricalOffset {Z : Type*} [MeasurableSpace Z] (m : Measure (ℝ × Z)) [SFinite m] (R : ℝ) :
    SFinite (empiricalOffset m R) := by unfold empiricalOffset; infer_instance

private theorem finiteS {Z : Type*} [MeasurableSpace Z] (m : Measure Z) [IsFiniteMeasure m] (D : ℝ) :
    (volume.prod m) (offsetSlab (-D) D) < ∞ := by
  rw [show offsetSlab (-D) D = Ico (-D) D ×ˢ (univ : Set Z) from prod_univ.symm, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [tA : TopologicalSpace A] [tB : TopologicalSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
  [PseudoMetrizableSpace A] [PseudoMetrizableSpace B] [OpensMeasurableSpace A] [OpensMeasurableSpace B]
  {v : A → ℝ} {w : B → ℝ}

/-- Deterministic pushforward theorem: weak convergence of the two finite
height restrictions suffices; no joint probabilistic hypothesis. -/
theorem tendsto_crossing_window (hv : Continuous v) (hw : Continuous w) (hvm : Measurable v) (hwm : Measurable w)
    (cv : ∀ a, |v a| ≤ 1) (cw : ∀ b, |w b| ≤ 1) (sep : Transverse v w)
    (ρ : Measure A) (σ : Measure B) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (M : ℕ → Measure (ℝ × A)) (N : ℕ → Measure (ℝ × B)) [∀ i, SFinite (M i)] [∀ i, SFinite (N i)]
    {U : Set CrossPlane} (hU : CrossWindow U) {D : ℝ} (hD : ∀ q ∈ U, |q.1| + |q.2| < D)
    (hM : ∀ i, M i (offsetSlab (-D) D) < ∞) (hN : ∀ i, N i (offsetSlab (-D) D) < ∞)
    (hA : ∀ f : (ℝ × A) →ᵇ ℝ, Tendsto (fun i => ∫ p in offsetSlab (-D) D, f p ∂M i) atTop
      (𝓝 (∫ p in offsetSlab (-D) D, f p ∂volume.prod ρ)))
    (hB : ∀ f : (ℝ × B) →ᵇ ℝ, Tendsto (fun i => ∫ p in offsetSlab (-D) D, f p ∂N i) atTop
      (𝓝 (∫ p in offsetSlab (-D) D, f p ∂volume.prod σ))) (f : MarkedCross A B →ᵇ ℝ) :
    Tendsto (fun i => ∫ p in Prod.fst ⁻¹' U, f p ∂crossing v w (M i) (N i)) atTop
      (𝓝 (∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w ρ σ))) := by
  let P i : FiniteMeasure (ℝ × A) := ⟨(M i).restrict (offsetSlab (-D) D), isFiniteMeasure_restrict.mpr (hM i).ne⟩
  let Q i : FiniteMeasure (ℝ × B) := ⟨(N i).restrict (offsetSlab (-D) D), isFiniteMeasure_restrict.mpr (hN i).ne⟩
  let p : FiniteMeasure (ℝ × A) := ⟨(volume.prod ρ).restrict (offsetSlab (-D) D), isFiniteMeasure_restrict.mpr (finiteS ρ D).ne⟩
  let q : FiniteMeasure (ℝ × B) := ⟨(volume.prod σ).restrict (offsetSlab (-D) D), isFiniteMeasure_restrict.mpr (finiteS σ D).ne⟩
  have hP : Tendsto P atTop (𝓝 p) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hA
  have hQ : Tendsto Q atTop (𝓝 q) := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr hB
  have hmap := measurable_crossMap hvm hwm
  have hh := CrossWeakTools.tendsto_map (CrossWeakTools.tendsto_prod hP hQ) (continuous_crossMap hv hw sep) hmap
  let W : Set (MarkedCross A B) := Prod.fst ⁻¹' U
  have hmW : MeasurableSet W := hU.measurableSet.preimage measurable_fst
  have hsub := cross_preimage_subset cv cw sep hD
  have hj := crossing_lebesgue hvm hwm sep ρ σ
  have hle : (((p.prod q).map (crossMap v w)) : Measure (MarkedCross A B)) ≤ volume.prod (crossIntensity v w ρ σ) := by
    rw [← hj]; apply Measure.map_mono _ hmap
    change ((volume.prod ρ).restrict (offsetSlab (-D) D)).prod ((volume.prod σ).restrict (offsetSlab (-D) D)) ≤ _
    rw [Measure.prod_restrict]; exact Measure.restrict_le_self
  let _ := finite_crossIntensity cv cw ρ σ
  have hbd : (((p.prod q).map (crossMap v w)) : Measure (MarkedCross A B)) (frontier W) = 0 := by
    apply nonpos_iff_eq_zero.mp; refine (hle _).trans_eq ?_
    rw [show W = U ×ˢ univ from prod_univ.symm, frontier_prod_univ_eq, Measure.prod_prod, hU.null_frontier, zero_mul]
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (CrossWeakTools.tendsto_cut hh hmW hbd) f
  change Tendsto (fun i => ∫ z in W, f z ∂crossing v w ((M i).restrict (offsetSlab (-D) D)) ((N i).restrict (offsetSlab (-D) D))) _
    (𝓝 (∫ z in W, f z ∂crossing v w ((volume.prod ρ).restrict (offsetSlab (-D) D)) ((volume.prod σ).restrict (offsetSlab (-D) D)))) at h
  simpa only [crossing_restrict_offsets hvm hwm _ _ hmW hsub, hj] using h

variable {Ω : Type*} [MeasurableSpace Ω] [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)}

/-- From any diverging real scales, extract one deterministic subsequence.
A.e. in the same sample, the crossing measure converges on **every** bounded
Lebesgue continuity window against **all** bounded continuous tests in
position and both marks (no compactness or probability normalization). -/
theorem IsStripKernel.exists_crossWeak_subseq_of_pseudoMetrizable (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
    (hv : Continuous v) (hw : Continuous w) (sep : Transverse v w) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ U, CrossWindow U → ∀ f : MarkedCross A B →ᵇ ℝ,
      Tendsto (fun n => ∫ p in Prod.fst ⁻¹' U, f p ∂empiricalCross v w (ν x) (κ x) (R (k n))) atTop
        (𝓝 (∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)))) := by
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  obtain ⟨a,ha,hA⟩ := K.exists_localWeak_subseq erg (fun j : ℕ => -(j:ℝ)) (fun j : ℕ => (j:ℝ)) hR
  obtain ⟨b,hb,hB⟩ := L.exists_localWeak_subseq erg (fun j : ℕ => -(j:ℝ)) (fun j : ℕ => (j:ℝ)) (hR.comp ha.tendsto_atTop)
  refine ⟨a ∘ b, ha.comp hb, ?_⟩
  filter_upwards [hA,hB,K.ae_locallyFinite,L.ae_locallyFinite] with x h₁ h₂ hx hy U hU f
  let _ := sigmaFinite_of_offsetSlab hx; let _ := sigmaFinite_of_offsetSlab hy
  obtain ⟨D,hD⟩ := hU.bounded
  obtain ⟨j,hj⟩ := exists_nat_gt D
  simp only [← crossing_scale K.measurable_speed L.measurable_speed]
  apply tendsto_crossing_window hv hw K.measurable_speed L.measurable_speed K.speed_bound L.speed_bound sep
    _ _ _ _ hU (fun q hq => (hD q hq).trans hj) (fun _ => empiricalOffset_finite hx ..) (fun _ => empiricalOffset_finite hy ..)
    (fun g => (h₁ j g).comp hb.tendsto_atTop) (h₂ j)

end
end E101.Stationary
