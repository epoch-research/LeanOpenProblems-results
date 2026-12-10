import Submission.Replica17.Measure.Saturation
import Submission.Replica17.Measure.TwoStepsJacobian
import Submission.Replica17.Measure.TwoStepsTranslate
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The two-step angular law

The sum of two independent directions in normalized turns has an absolutely
continuous planar law, even though the one-step law is singular. We use
`Measure24.σ` and `Measure24.α` from `Measure24.Saturation` throughout.
-/

open Set MeasureTheory MeasureTheory.Measure Filter Metric
open scoped ENNReal Topology symmDiff
noncomputable section
namespace Measure24

/-- Displacement in two unit steps, parametrized by turns. -/
def stepSum (p : ℝ × ℝ) : ℂ := α p.1 + α p.2

@[fun_prop] theorem continuous_stepSum : Continuous stepSum :=
  (continuous_α.comp continuous_fst).add (continuous_α.comp continuous_snd)

/-- The planar law of the two-step displacement. -/
def twoStepLaw : Measure ℂ := (σ.prod σ).map stepSum

instance : IsProbabilityMeasure twoStepLaw :=
  Measure.isProbabilityMeasure_map continuous_stepSum.measurable.aemeasurable

/-- In full turn coordinates, `stepSum` pulls back planar null sets to null sets. -/
theorem qmp_stepSum : QuasiMeasurePreserving stepSum volume volume := by
  have hscale := quasiMeasurePreserving_smul (volume : Measure (ℝ × ℝ))
    (r := 2 * Real.pi) (by positivity)
  exact TwoStepsJacobian.qmp_sum_unit.comp hscale

/-- The pushforward of the *restricted* product law on `[0,1)²` is absolutely
continuous with respect to planar Lebesgue measure. -/
theorem twoStepLaw_ac : twoStepLaw ≪ volume := by
  have hσ : σ ≪ volume := absolutelyContinuous_restrict
  exact (qmp_stepSum.mono_left (hσ.prod hσ)).absolutelyContinuous

/-- Integrate an observable of the two-step displacement directly over its
planar law, or equivalently over the two independent angular parameters. -/
theorem integral_twoStepLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Integrable f twoStepLaw) :
    ∫ z, f z ∂twoStepLaw = ∫ t, ∫ s, f (α t + α s) ∂σ ∂σ := by
  calc
    _ = ∫ p, f (stepSum p) ∂σ.prod σ :=
      integral_map continuous_stepSum.measurable.aemeasurable hf.aestronglyMeasurable
    _ = _ := integral_prod _ (hf.comp_measurable continuous_stepSum.measurable)

/-- Translation in the two-step integral is `L¹`-continuous even for a merely
Borel bounded real-valued observable. The base point `x` is arbitrary. -/
theorem tendsto_twoStep_abs_sub {b : ℂ → ℝ} (hb : Measurable b) {M : ℝ}
    (hM : ∀ z, |b z| ≤ M) (x : ℂ) :
    Tendsto (fun y => ∫ t, ∫ s, |b (y + α t + α s) - b (x + α t + α s)| ∂σ ∂σ)
      (𝓝 x) (𝓝 0) := by
  have h := tendsto_translate_ac twoStepLaw twoStepLaw_ac hb hM x
  refine h.congr' (.of_forall fun y => ?_)
  let f (z : ℂ) := |b (y + z) - b (x + z)|
  have hm (a : ℂ) : Measurable (fun z => b (a + z)) := hb.comp (measurable_const.add measurable_id)
  have hf : Integrable f twoStepLaw := by
    apply Integrable.of_bound ((hm y).sub (hm x)).norm.aestronglyMeasurable (2 * M)
    refine .of_forall fun z => ?_
    change |(|b (y + z) - b (x + z)|)| ≤ 2 * M
    rw [abs_abs]
    linarith [abs_sub (b (y + z)) (b (x + z)), hM (y + z), hM (x + z)]
  simpa only [f, add_assoc] using integral_twoStepLaw hf

/-- **Two-step translation continuity for a Borel set**. There is no boundary
regularity or finite-area hypothesis on `A`, and the limit holds at every `x`. -/
theorem tendsto_twoStep_indicator {A : Set ℂ} (hA : MeasurableSet A) (x : ℂ) :
    Tendsto (fun y => ∫ t, ∫ s,
      |A.indicator (fun _ => (1 : ℝ)) (y + α t + α s) -
       A.indicator (fun _ => (1 : ℝ)) (x + α t + α s)| ∂σ ∂σ) (𝓝 x) (𝓝 0) := by
  refine tendsto_twoStep_abs_sub (measurable_const.indicator hA) (M := 1) ?_ x
  intro z
  by_cases hz : z ∈ A <;> simp [Set.indicator, hz]

end Measure24
