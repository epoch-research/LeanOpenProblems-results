import Submission.E101.Stationary.CrossCell

/-! # Measurable rectangular mark tests

For prescribed measurable mark sets we need **no mark boundary hypothesis**.
Equip each mark space temporarily with the initial topology of (speed,
indicator of membership). This cheap device makes the desired membership
test clopen without changing either sigma algebra or any offset measure.
-/

namespace E101.Stationary
open MeasureTheory Set Filter TopologicalSpace Topology ProbabilityTheory
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section

private theorem exists_test_topology {A : Type*} [MeasurableSpace A] {v : A → ℝ} (hv : Measurable v)
    {s : Set A} (hs : MeasurableSet s) : ∃ _ : TopologicalSpace A,
    SecondCountableTopology A ∧ PseudoMetrizableSpace A ∧ OpensMeasurableSpace A ∧ Continuous v ∧ IsClopen s := by
  classical
  let e (a : A) : ℝ × Bool := (v a, if a ∈ s then true else false)
  let _ : TopologicalSpace A := induced e inferInstance
  have hi : IsInducing e := IsInducing.induced _
  have hm : Measurable e := hv.prodMk (Measurable.ite hs measurable_const measurable_const)
  refine ⟨‹TopologicalSpace A›, hi.secondCountableTopology, hi.pseudoMetrizableSpace, ?_, hi.continuous.fst, ?_⟩
  · apply opensMeasurableSpace_iff_forall_measurableSet.mpr; intro u hu
    obtain ⟨t,ht,rfl⟩ := hi.isOpen_iff.mp hu; exact hm ht.measurableSet
  · have he : (fun a => (e a).2) ⁻¹' {true} = s := by ext a; simp [e]
    rw [← he]; exact (isClopen_discrete _).preimage hi.continuous.snd

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [AddAction (ℤ × ℤ) Ω] [MeasurableConstVAdd (ℤ × ℤ) Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Kernel Ω (ℝ × A)} {κ : Kernel Ω (ℝ × B)} {v : A → ℝ} {w : B → ℝ}

/-- One prescribed mark rectangle, including positive-boundary-mass sets.
The scalar observation is the **unscaled** `[0,R)²` count divided by `R²`.
In particular it can be matched exactly to the lattice sum at integer `R`. -/
theorem IsStripKernel.exists_crossRect_subseq (K : IsStripKernel μ ν v) (L : IsStripKernel μ κ w)
    (erg : PairErgodic (((1,0) : ℤ × ℤ) +ᵥ ·) (((0,1) : ℤ × ℤ) +ᵥ ·) μ) (sep : Transverse v w)
    {s : Set A} {t : Set B} (hs : MeasurableSet s) (ht : MeasurableSet t) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂μ, Tendsto (fun i => (R (k i) * R (k i))⁻¹ *
      (crossing v w (ν x) (κ x)).real (crossSquare (R (k i)) ×ˢ (s ×ˢ t))) atTop
      (𝓝 ((crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)).real (s ×ˢ t))) := by
  obtain ⟨tA,scA,pmA,omA,hv,hsc⟩ := exists_test_topology K.measurable_speed hs
  obtain ⟨tB,scB,pmB,omB,hw,htc⟩ := exists_test_topology L.measurable_speed ht
  let _ := K.finite_markMarginal; let _ := L.finite_markMarginal
  let d := crossIntensity v w (stripMarkMarginal μ ν) (stripMarkMarginal μ κ)
  let _ : IsFiniteMeasure d := finite_crossIntensity K.speed_bound L.speed_bound _ _
  let U := crossSquare 1
  let T := s ×ˢ t
  let F := BoundedContinuousFunction.indicator (Prod.snd ⁻¹' T : Set (MarkedCross A B)) ((hsc.prod htc).preimage continuous_snd)
  have test (m : Measure (MarkedCross A B)) : (∫ p in Prod.fst ⁻¹' U, F p ∂m) = m.real (U ×ˢ T) := by
    have hm : MeasurableSet (Prod.snd ⁻¹' T : Set (MarkedCross A B)) := (hs.prod ht).preimage measurable_snd
    change (∫ p in Prod.fst ⁻¹' U, (Prod.snd ⁻¹' T).indicator 1 p ∂m) = _
    rw [integral_indicator_one hm, measureReal_restrict_apply hm]
    congr 1; ext p; exact and_comm
  obtain ⟨k,hk,he⟩ := K.exists_crossWeak_subseq_of_pseudoMetrizable L erg hv hw sep hR
  refine ⟨k,hk,he.mono fun x hx => ?_⟩
  have H := hx U crossWindow_unit F
  change Tendsto _ _ (𝓝 (∫ p in Prod.fst ⁻¹' U, F p ∂volume.prod d)) at H
  simp only [test, measureReal_prod_prod, measureReal_def (μ := volume), U, volume_crossSquare_one, ENNReal.toReal_one, one_mul] at H
  refine H.congr' ?_
  filter_upwards [(hR.comp hk.tendsto_atTop).eventually_gt_atTop 0] with i hi
  exact empiricalCross_unit _ _ hi (hs.prod ht)

end
end E101.Stationary
