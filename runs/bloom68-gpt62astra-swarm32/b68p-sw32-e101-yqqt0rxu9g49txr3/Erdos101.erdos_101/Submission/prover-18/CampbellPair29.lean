import Mathlib

namespace Erdos101.CampbellPair

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {Ω Base D Z T : Type*} [MeasurableSpace Ω] [MeasurableSpace Base]
  [MeasurableSpace D] [MeasurableSpace Z] [MeasurableSpace T]

/-- Unnormalized sampling measure on `(original sample, selected tag)`. -/
noncomputable abbrev source (μ : Measure Ω) (J : Kernel Base Z) {π : Ω → Base}
    (hπ : Measurable π) : Measure (Ω × Z) := μ ⊗ₘ J.comap π hπ

/-- A base-only enumeration. An index contributes one copy of its tag precisely
on `active i`. Coincident tags from different indices are counted separately. -/
structure Enumeration (I Base Z : Type*) [MeasurableSpace Base] [MeasurableSpace Z] where
  active : I → Set Base
  measurable_active : ∀ i, MeasurableSet (active i)
  tag : I → Base → Z
  measurable_tag : ∀ i, Measurable (tag i)

namespace Enumeration

variable {I : Type*} [Countable I] (e : Enumeration I Base Z)

open scoped Classical in
/-- Counting measure on the selected tags. There is no bound on the number selected. -/
noncomputable def kernel : Kernel Base Z :=
  Kernel.sum fun i ↦ Kernel.piecewise (e.measurable_active i)
    (Kernel.deterministic _ (e.measurable_tag i)) 0

instance : IsSFiniteKernel e.kernel := by classical unfold kernel; infer_instance

open scoped Classical in
theorem kernel_apply (b : Base) :
    e.kernel b = Measure.sum (fun i ↦ if b ∈ e.active i then Measure.dirac (e.tag i b) else 0) := by
  simp only [kernel, Kernel.sum_apply, Kernel.piecewise_apply, Kernel.deterministic_apply,
    zero_apply]

/-- Expansion of Campbell sampling into one restricted pushforward per actual
index. In particular, `kernel` really performs the indicated counting even when
the number of selected indices varies with the sample. -/
theorem source_eq_sum {μ : Measure Ω} [SFinite μ] {π : Ω → Base} (hπ : Measurable π) :
    source μ e.kernel hπ = Measure.sum (fun i ↦ (μ.restrict (π ⁻¹' e.active i)).map
      (fun ω ↦ (ω, e.tag i (π ω)))) := by
  classical
  ext s hs
  let f (i : I) (ω : Ω) := (ω, e.tag i (π ω))
  have hf (i : I) : Measurable (f i) := measurable_id.prodMk ((e.measurable_tag i).comp hπ)
  let hit (i : I) := (f i ⁻¹' s) ∩ (π ⁻¹' e.active i)
  have hm (i : I) : MeasurableSet (hit i) := (hf i hs).inter (hπ (e.measurable_active i))
  rw [Measure.compProd_apply hs, Measure.sum_apply _ hs]
  calc
    _ = ∫⁻ ω, ∑' i, (hit i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ := by
      apply lintegral_congr
      intro ω
      rw [Kernel.comap_apply, e.kernel_apply, Measure.sum_apply _ (measurable_prodMk_left hs)]
      apply tsum_congr
      intro i
      by_cases ha : π ω ∈ e.active i
      · rw [if_pos ha, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
        simp [indicator, hit, f, ha]
      · simp [ha, indicator, hit, f]
    _ = _ := by
      rw [lintegral_tsum (fun i ↦ (measurable_one.indicator (hm i)).aemeasurable)]
      apply tsum_congr
      intro i
      change (∫⁻ ω, (hit i).indicator (1 : Ω → ℝ≥0∞) ω ∂μ) = ((μ.restrict _).map (f i)) s
      rw [lintegral_indicator_one (hm i), Measure.map_apply (hf i) hs,
        Measure.restrict_apply (hf i hs)]

end Enumeration

end Erdos101.CampbellPair
