import Submission.Scratch7Core.ComponentAction
import Submission.Scratch7Core.ComponentEvents

/-!
# Conditioning on a finite nonempty component set

A positive expected count of true events need not imply that the active graph is
nonempty almost surely. `R.goodPart μ` conditions on finite *and* nonempty, on
exactly the original sample space. Restriction loses no true events (up to null
sets); only the normalization changes their expected count. In particular the
conditioning is not size biasing by the number of events or components.
-/

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace Erdos101.ComponentSelection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace RelField

variable (R : RelField Ω)

/-- Samples admitting a finite, nonempty fiber of component representatives. -/
def goodSet : Set Ω := {w | R.reps.Good w}

theorem measurableSet_goodSet : MeasurableSet R.goodSet := R.reps.measurableSet_good

/-- Normalized restriction, without changing the base type, action, or label layout. -/
noncomputable abbrev goodPart (μ : Measure Ω) : Measure Ω := ProbabilityTheory.cond μ R.goodSet

theorem goodPart_eq (μ : Measure Ω) : R.goodPart μ = (μ R.goodSet)⁻¹ • μ.restrict R.goodSet := rfl

theorem goodPart_absolutelyContinuous (μ : Measure Ω) : R.goodPart μ ≪ μ := cond_absolutelyContinuous

theorem ae_good_goodPart (μ : Measure Ω) : ∀ᵐ w ∂R.goodPart μ, R.reps.Good w :=
  ae_cond_mem R.measurableSet_goodSet

theorem isProbabilityMeasure_goodPart [IsFiniteMeasure μ] (hpos : 0 < μ R.goodSet) :
    IsProbabilityMeasure (R.goodPart μ) := cond_isProbabilityMeasure hpos.ne'

/-- Shift-by-shift stationarity. Even the transport need hold only a.e. for this
one shift: no common conull set is needed for an uncountable family of shifts. -/
theorem measurePreserving_goodPart {T : Ω → Ω} {label : Ω → ℕ → ℕ}
    (hT : MeasurePreserving T μ μ) (ht : ∀ᵐ w ∂μ, R.Transport R w (T w) (label w)) :
    MeasurePreserving T (R.goodPart μ) (R.goodPart μ) := by
  have he : T ⁻¹' R.goodSet =ᵐ[μ] R.goodSet := ht.mono fun _ h => propext h.good_iff.symm
  have hr := hT.restrict_preimage R.measurableSet_goodSet
  rw [Measure.restrict_congr_set he] at hr
  exact hr.smul_measure _

/-- The parameter type is arbitrary; the exceptional sets can depend on `g`. -/
theorem measurePreserving_goodPart_family {Γ : Type*} {T : Γ → Ω → Ω} {label : Γ → Ω → ℕ → ℕ}
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (ht : ∀ g, ∀ᵐ w ∂μ, R.Transport R w (T g w) (label g w)) :
    ∀ g, MeasurePreserving (T g) (R.goodPart μ) (R.goodPart μ) :=
  fun g => R.measurePreserving_goodPart (hT g) (ht g)

section Density

variable {d : Ω → ℝ≥0∞} (hfin : ∀ᵐ w ∂μ, (R.reps.fiber w).Finite)
  (ha : ∀ᵐ w ∂μ, d w ≠ 0 → (R.active w).Nonempty)
include hfin ha

/-- A sample density supported on samples with an active label loses no mass
under the unnormalized restriction. Infinite exceptional fibers are harmless. -/
theorem setLIntegral_goodSet : (∫⁻ w in R.goodSet, d w ∂μ) = ∫⁻ w, d w ∂μ := by
  rw [← lintegral_indicator R.measurableSet_goodSet]
  apply lintegral_congr_ae
  filter_upwards [hfin, ha] with w hw hact
  by_cases h : d w = 0
  · simp [h]
  · obtain ⟨i, hi⟩ := hact h
    exact indicator_of_mem (show w ∈ R.goodSet from ⟨hw, R.least w i, R.least_mem hi⟩) _

theorem measure_goodSet_pos_of_lintegral (hpos : 0 < ∫⁻ w, d w ∂μ) : 0 < μ R.goodSet := by
  refine pos_iff_ne_zero.mpr fun hz => hpos.ne' ?_
  rw [← R.setLIntegral_goodSet hfin ha]
  exact setLIntegral_measure_zero _ _ hz

/-- Exact renormalization, with no uniform upper bound on a count or a fiber size. -/
theorem lintegral_goodPart : (∫⁻ w, d w ∂R.goodPart μ) = (μ R.goodSet)⁻¹ * ∫⁻ w, d w ∂μ := by
  rw [R.goodPart_eq, lintegral_smul_measure, R.setLIntegral_goodSet hfin ha, smul_eq_mul]

end Density

/-- Applies in particular to the constant counting kernel on `ℕ`. Only a.e.
true events need active tags; no assertion is made about false event names. -/
theorem goodPart_event_mass {Z : Type*} [MeasurableSpace Z] [IsFiniteMeasure μ]
    (K : Kernel Ω Z) [IsSFiniteKernel K] {E : Set (Ω × Z)} (hE : MeasurableSet E)
    {tag : Ω × Z → ℕ} (hfin : ∀ᵐ w ∂μ, (R.reps.fiber w).Finite)
    (ha : ∀ᵐ q ∂(μ ⊗ₘ K), q ∈ E → tag q ∈ R.active q.1) (hmass : (μ ⊗ₘ K) E ∈ Ioo 0 ∞) :
    0 < μ R.goodSet ∧ (R.goodPart μ ⊗ₘ K) E ∈ Ioo 0 ∞ := by
  have hd : ∀ᵐ w ∂μ, K w (Prod.mk w ⁻¹' E) ≠ 0 → (R.active w).Nonempty := by
    filter_upwards [Measure.ae_ae_of_ae_compProd ha] with w hw hne
    by_contra hempty
    exact hne <| measure_eq_zero_iff_ae_notMem.mpr (hw.mono fun z hz he => hempty ⟨_, hz he⟩)
  rw [Measure.compProd_apply hE] at hmass ⊢
  have hG := R.measure_goodSet_pos_of_lintegral hfin hd hmass.1
  rw [R.lintegral_goodPart hfin hd]
  exact ⟨hG, ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _)) hmass.1.ne',
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hG) hmass.2⟩

/-- The selected count is dominated by the unthinned count. The base marginal
of `carrierLaw` is used here, not a count for independently resampled events. -/
theorem expected_retained_le {Z : Type*} [MeasurableSpace Z] [SFinite μ]
    (K : Kernel Ω Z) [IsSFiniteKernel K] {E : Set (Ω × Z)} (hE : MeasurableSet E)
    (tag : Ω × Z → ℕ) (hg : ∀ᵐ w ∂μ, R.reps.Good w) :
    (∫⁻ p : R.Selected, K p.val.1 {z | (p.val.1, z) ∈ E ∧ R.rel p.val.1 (tag (p.val.1, z)) p.val.2}
      ∂(R.reps.carrierLaw μ)) ≤ (μ ⊗ₘ K) E := by
  rw [Measure.compProd_apply hE, ← (R.reps.measurePreserving_base hg).lintegral_comp
    (Kernel.measurable_kernel_prodMk_left (κ := K) hE)]
  exact lintegral_mono fun _ => measure_mono fun _ h => h.1

/-- Unit-cell use site. `μ.prod Measure.count E` is the expected number of true
names in the cell, including multiplicity when different names have equal tags.
Both the original cell count under the new law and the retained count on the
actual selected extension have strictly positive, finite expectations. -/
theorem goodPart_unitCell [IsFiniteMeasure μ] {E : Set (Ω × ℕ)} (hE : MeasurableSet E)
    {tag : Ω × ℕ → ℕ} (ht : Measurable tag) (hfin : ∀ᵐ w ∂μ, (R.reps.fiber w).Finite)
    (ha : ∀ᵐ q ∂μ.prod Measure.count, q ∈ E → tag q ∈ R.active q.1)
    (hmass : μ.prod Measure.count E ∈ Ioo 0 ∞) :
    0 < μ R.goodSet ∧ IsProbabilityMeasure (R.goodPart μ) ∧
    (R.goodPart μ).prod Measure.count E ∈ Ioo 0 ∞ ∧
    (∫⁻ p : R.Selected, Measure.count {n | (p.val.1, n) ∈ E ∧
      R.rel p.val.1 (tag (p.val.1, n)) p.val.2} ∂(R.reps.carrierLaw (R.goodPart μ))) ∈ Ioo 0 ∞ := by
  let K := Kernel.const Ω (Measure.count : Measure ℕ)
  have haK : ∀ᵐ q ∂(μ ⊗ₘ K), q ∈ E → tag q ∈ R.active q.1 := by
    simpa only [K, Measure.compProd_const] using ha
  obtain ⟨hG, hc⟩ := R.goodPart_event_mass K hE hfin haK
    (by simpa only [K, Measure.compProd_const] using hmass)
  have hg := R.ae_good_goodPart μ
  refine ⟨hG, R.isProbabilityMeasure_goodPart hG, ?_, ?_, ?_⟩
  · simpa only [K, Measure.compProd_const] using hc
  · exact R.expected_retained_pos K ht hE hc.1 hg
      (((R.goodPart_absolutelyContinuous μ).compProd_left K).ae_le haK)
  · exact (R.expected_retained_le K hE tag hg).trans_lt hc.2

end RelField

/-- An existing exact action on `R.Selected` remains unchanged. Each of its
shifts preserves the selected extension of the conditioned measure. -/
theorem RelabelAction.measurePreserving_act_goodPart {Γ : Type*} [Monoid Γ] [MulAction Γ Ω]
    {R : RelField Ω} (A : RelabelAction R Γ) (g : Γ) (hT : MeasurePreserving (fun w : Ω => g • w) μ μ) :
    MeasurePreserving (A.act g) (R.reps.carrierLaw (R.goodPart μ)) (R.reps.carrierLaw (R.goodPart μ)) :=
  A.measurePreserving_act g (R.measurePreserving_goodPart hT (ae_of_all μ (A.transport g)))
    (R.ae_good_goodPart μ)

end Erdos101.ComponentSelection
