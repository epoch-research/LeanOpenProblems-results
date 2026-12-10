import Submission.HN.BochnerDual

/-! # Fourier uniqueness on the discrete dual
The linear span of coordinate phases is a unital complex star-subalgebra
separating the characters; it is uniformly dense. In particular the full
joint law, not just the individual marginals, is fixed by its coefficients.
-/

open MeasureTheory Set Submodule
noncomputable section
namespace HNFormal.Bochner
variable {G : Type*} [AddCommGroup G]
local instance : CompactSpace (Dual G) := dual_compact

private def trigAlgebra : StarSubalgebra ℂ C(Dual G, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range phase)
  star_mem' := by
    change Algebra.adjoin ℂ (range (phase (G := G))) ≤ star (Algebra.adjoin ℂ (range phase))
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨-a, phase_neg a⟩

private lemma trigAlgebra_span : (trigAlgebra (G := G)).toSubalgebra.toSubmodule =
    span ℂ (range phase) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, phase_zero⟩ ?_ hx
  rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  exact ⟨a+b, phase_add a b⟩

private lemma trigAlgebra_sep : (trigAlgebra (G := G)).SeparatesPoints := by
  intro w z h
  obtain ⟨a, ha⟩ : ∃ a, w.val a ≠ z.val a := by
    contrapose! h
    exact Subtype.ext (funext h)
  refine ⟨_, ⟨phase a, Algebra.subset_adjoin (mem_range_self a), rfl⟩, ?_⟩
  exact fun he ↦ ha (AddCircle.injective_toCircle one_ne_zero (Subtype.ext he))

/-- Stone–Weierstrass for the actual character coordinates (the *linear* span suffices). -/
theorem span_phase_closure : (span ℂ (range (phase (G := G)))).topologicalClosure = ⊤ := by
  rw [← trigAlgebra_span]
  exact congrArg (fun S : StarSubalgebra ℂ C(Dual G, ℂ) ↦ S.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ trigAlgebra_sep)

variable [Countable G]
local instance : TopologicalSpace.PseudoMetrizableSpace (Dual G) :=
  Topology.IsInducing.subtypeVal.pseudoMetrizableSpace

/-- The coordinate phases in `Lᵖ`, in particular `L²` for the scalar cyclic model. -/
abbrev phaseLp (p : ENNReal) [Fact (1 ≤ p)] (μ : Measure (Dual G)) [IsFiniteMeasure μ] (a : G) :
    Lp ℂ p μ := ContinuousMap.toLp p μ ℂ (phase a)

/-- Phase polynomials are dense even for a singular finite Borel measure on the dual. -/
theorem span_phaseLp_closure (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (μ : Measure (Dual G)) [IsFiniteMeasure μ] : (span ℂ (range (phaseLp p μ))).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ μ ℂ hp).topologicalClosure_map_submodule span_phase_closure
  rw [Submodule.map_span, ← range_comp]
  rfl

private def intTest (μ : Measure (Dual G)) [IsFiniteMeasure μ] : C(Dual G, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private lemma intTest_eq (μ : Measure (Dual G)) [IsFiniteMeasure μ] (f : C(Dual G, ℂ)) :
    intTest μ f = ∫ w, f w ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  rw [← L1.integral_eq', L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp μ f)

/-- **Fourier uniqueness** for finite measures on the concrete, countable-coordinate dual. -/
theorem measure_ext {μ ν : Measure (Dual G)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a : G, ∫ w, phase a w ∂μ = ∫ w, phase a w ∂ν) : μ = ν := by
  have he : intTest μ = intTest ν := ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_phase_closure)
    (by rintro _ ⟨a, rfl⟩; simpa only [intTest_eq] using h a)
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Dual G, ℂ) := ⟨fun w ↦ (f w : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have eg := DFunLike.congr_fun he g
  simp only [intTest_eq, g, ContinuousMap.coe_mk, integral_complex_ofReal, Complex.ofReal_inj] at eg
  exact eg

/-- Put a random additive character on the coordinate dual without any sample-space action. -/
def asDual {Ω : Type*} (χ : Ω → G →+ UnitAddCircle) (w : Ω) : Dual G :=
  ⟨χ w, map_zero _, map_add _⟩

omit [Countable G] in
lemma measurable_asDual {Ω : Type*} [MeasurableSpace Ω] (χ : Ω → G →+ UnitAddCircle)
    (h : ∀ a, Measurable (fun w ↦ χ w a)) : Measurable (asDual χ) :=
  (measurable_pi_lambda _ h).subtype_mk

/-- Matching coefficients imply matching joint laws of all coordinates of two
random characters, even on different source measure spaces. -/
theorem jointLaw_eq_of_phase_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (χ : Ω → G →+ UnitAddCircle) (ψ : Ω' → G →+ UnitAddCircle)
    (hm : ∀ a, Measurable (fun w ↦ χ w a)) (hn : ∀ a, Measurable (fun w ↦ ψ w a))
    (h : ∀ a : G, ∫ w, (AddCircle.toCircle (χ w a) : ℂ) ∂μ = ∫ w, (AddCircle.toCircle (ψ w a) : ℂ) ∂ν) :
    μ.map (fun w (a : G) ↦ χ w a) = ν.map (fun w (a : G) ↦ ψ w a) := by
  have e : μ.map (asDual χ) = ν.map (asDual ψ) := by
    apply measure_ext
    intro a
    rw [integral_map (measurable_asDual χ hm).aemeasurable (measurable_phase a).aestronglyMeasurable,
      integral_map (measurable_asDual ψ hn).aemeasurable (measurable_phase a).aestronglyMeasurable]
    exact h a
  simpa only [Function.comp_def, asDual, Measure.map_map measurable_subtype_coe (measurable_asDual _ hm),
    Measure.map_map measurable_subtype_coe (measurable_asDual _ hn)] using
    congrArg (Measure.map (Subtype.val : Dual G → G → UnitAddCircle)) e

end HNFormal.Bochner
