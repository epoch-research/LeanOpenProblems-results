import Submission.E101.Stationary.CrossWeak
import Submission.E101.Stationary.CrossKernel

/-! # Full real-scale weak sampler

The finite-product portmanteau argument uses pseudometrizability internally.
For the stationary sampler, a countable basis of measurable opens can instead
be made clopen on the *same measurable space*. Extract using this finer
pseudometrizable topology, then forget it. In particular the mark hypotheses
here are those of `StripWeak`, without any compactness or separation axiom.
-/

namespace E101.Stationary
open MeasureTheory Set Filter TopologicalSpace Topology ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

private theorem measurable_refinement (X : Type*) [t : TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] : ∃ u : TopologicalSpace X, u ≤ t ∧
      @SecondCountableTopology X u ∧ @PseudoMetrizableSpace X u ∧ @OpensMeasurableSpace X u _ := by
  classical
  let I := countableBasis X
  have hI : t = generateFrom I := (isBasis_countableBasis X).eq_generateFrom
  let e (x : X) (i : I) : Bool := if x ∈ i.val then true else false
  have hm : Measurable e := measurable_pi_lambda _ fun i =>
    Measurable.ite (isOpen_of_mem_countableBasis i.property).measurableSet measurable_const measurable_const
  let u := induced e inferInstance
  let _ : TopologicalSpace X := u
  have he : IsInducing e := IsInducing.induced _
  refine ⟨u, le_trans (le_generateFrom (g := I) ?_) hI.ge, he.secondCountableTopology, he.pseudoMetrizableSpace, ?_⟩
  · intro s hs
    let i : I := ⟨s,hs⟩
    have eqs : (fun x => e x i) ⁻¹' {true} = s := by ext x; simp [e, i]
    rw [← eqs]; exact (isOpen_discrete _).preimage ((continuous_apply i).comp he.continuous)
  · apply opensMeasurableSpace_iff_forall_measurableSet.mpr; intro s hs
    obtain ⟨t,ht,rfl⟩ := he.isOpen_iff.mp hs; exact hm ht.measurableSet

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [tA : TopologicalSpace A] [tB : TopologicalSpace B] [SecondCountableTopology A] [SecondCountableTopology B]
  [OpensMeasurableSpace A] [OpensMeasurableSpace B]
  [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {v : A → ℝ} {w : B → ℝ}
  (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
  (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ)
  (hv : Continuous v) (hw : Continuous w) (sep : Transverse v w)
include K L erg hv hw sep

/-- On the same deterministic extraction, a.e. convergence for every window
and every test of position and both marks. No topology on the sample space. -/
theorem IsStripKernel.exists_crossWeak_subseq {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, ∀ U, CrossWindow U → ∀ f : MarkedCross A B →ᵇ ℝ,
      Tendsto (fun n => ∫ p in Prod.fst ⁻¹' U, f p ∂empiricalCross v w (ν x) (κ x) (R (k n))) atTop
        (𝓝 (∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)))) := by
  obtain ⟨a,ha,scA,pmA,omA⟩ := measurable_refinement A
  obtain ⟨b,hb,scB,pmB,omB⟩ := measurable_refinement B
  have H := K.exists_crossWeak_subseq_of_pseudoMetrizable (tA := a) (tB := b) L erg
    (@Continuous.comp A A ℝ a tA _ id v hv (continuous_id_of_le ha))
    (@Continuous.comp B B ℝ b tB _ id w hw (continuous_id_of_le hb)) sep hR
  obtain ⟨k,hk,he⟩ := H
  refine ⟨k,hk,he.mono fun x hx U hU f => ?_⟩
  have hab := @TopologicalSpace.prod_mono CrossPlane (A × B) _ _ _ _ (le_refl (inferInstance : TopologicalSpace CrossPlane))
    (TopologicalSpace.prod_mono ha hb)
  let orig := @instTopologicalSpaceProd CrossPlane (A × B) inferInstance (@instTopologicalSpaceProd A B tA tB)
  let finer := @instTopologicalSpaceProd CrossPlane (A × B) inferInstance (@instTopologicalSpaceProd A B a b)
  exact hx U hU (@BoundedContinuousFunction.compContinuous _ _ orig _ _ finer f
    (@ContinuousMap.mk _ _ finer orig id (continuous_id_of_le hab)))

/-- In particular at *full real scales* each bounded continuous macroscopic
observation converges in probability to its deterministic value. -/
theorem IsStripKernel.tendstoInMeasure_crossWindow {U : Set CrossPlane} (hU : CrossWindow U) (f : MarkedCross A B →ᵇ ℝ) :
    TendstoInMeasure μ (fun (R : ℝ) x => ∫ p in Prod.fst ⁻¹' U, f p ∂empiricalCross v w (ν x) (κ x) R) atTop
      (fun _ => ∫ p in Prod.fst ⁻¹' U, f p ∂volume.prod (crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ))) := by
  have hme (R : ℝ) : AEMeasurable (fun x => ∫ p in Prod.fst ⁻¹' U, f p ∂empiricalCross v w (ν x) (κ x) R) μ := by
    let P : Kernel (Measure (MarkedCross A B)) (MarkedCross A B) := {
      toFun m := (((ENNReal.ofReal R⁻¹)^2 • m.map (crossScale R))).restrict (Prod.fst ⁻¹' U)
      measurable' := Measure.measurable_of_measurable_coe _ fun T hT => by
        have hS := hT.inter (hU.measurableSet.preimage (measurable_fst (β := A × B)))
        simp only [Measure.restrict_apply hT, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_crossScale _) hS]
        exact measurable_const.mul (Measure.measurable_coe (hS.preimage (measurable_crossScale _))) }
    exact (f.continuous.measurable.stronglyMeasurable.integral_kernel (κ := P)).measurable.comp_aemeasurable (K.aemeasurable_crossing L)
  intro ε hε
  apply Filter.tendsto_of_seq_tendsto; intro R hR
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun i => (hme (R i)).aestronglyMeasurable)).mpr _ ε hε
  intro j hj
  obtain ⟨k,hk,he⟩ := K.exists_crossWeak_subseq L erg hv hw sep (hR.comp hj.tendsto_atTop)
  exact ⟨k,hk,he.mono fun x hx => hx U hU f⟩

end
end E101.Stationary
