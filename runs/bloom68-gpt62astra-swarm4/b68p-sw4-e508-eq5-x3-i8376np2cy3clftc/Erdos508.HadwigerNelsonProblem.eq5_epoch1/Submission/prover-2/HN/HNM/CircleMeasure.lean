import Submission.HN.HNM.Basic

/-! # A random step with uniform angle

Push normalized Haar probability on `ℝ / (2πℤ)` into the complex plane.  Translation
of the angle by `π` is exactly negation of the resulting step.
-/

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace HNM.CircleConstruction
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The unit vector at an angle, as a complex number. -/
def step (a : AddCircle (2 * π)) : ℂ := (AddCircle.homeomorphCircle' a : Circle)

theorem continuous_step : Continuous step :=
  continuous_subtype_val.comp AddCircle.homeomorphCircle'.continuous

/-- Our probability measure on complex steps. -/
def stepMeasure : Measure ℂ := AddCircle.haarAddCircle.map step

instance prob : IsProbabilityMeasure stepMeasure :=
  Measure.isProbabilityMeasure_map continuous_step.measurable.aemeasurable

theorem step_add_pi (a : AddCircle (2 * π)) : step (a + (π : AddCircle (2 * π))) = -step a := by
  have h (b : Real.Angle) : ((b + (π : Real.Angle)).toCircle : ℂ) = -(b.toCircle : ℂ) := by
    simp [Complex.exp_pi_mul_I]
  exact h a

theorem neg_preserving : MeasurePreserving (fun z : ℂ => -z) stepMeasure stepMeasure := by
  refine ⟨measurable_neg, ?_⟩
  unfold stepMeasure
  rw [Measure.map_map measurable_neg continuous_step.measurable]
  have hf : (fun z : ℂ => -z) ∘ step = step ∘ (fun a => a + (π : AddCircle (2 * π))) :=
    funext fun a => (step_add_pi a).symm
  rw [hf, ← Measure.map_map continuous_step.measurable (by fun_prop),
    (measurePreserving_add_right AddCircle.haarAddCircle (π : AddCircle (2 * π))).map_eq]

theorem unit_ae : ∀ᵐ u ∂stepMeasure, ‖u‖ = 1 := by
  apply (ae_map_iff continuous_step.measurable.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2
  exact ae_of_all _ fun a => (AddCircle.homeomorphCircle' a).norm_coe

theorem pos_open (u : ℂ) (hu : ‖u‖ = 1) (V : Set ℂ) (hV : IsOpen V) (huV : u ∈ V) :
    0 < stepMeasure V := by
  rw [stepMeasure, Measure.map_apply continuous_step.measurable hV.measurableSet]
  apply (hV.preimage continuous_step).measure_pos AddCircle.haarAddCircle
  let c : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  refine ⟨AddCircle.homeomorphCircle'.symm c, ?_⟩
  simpa only [mem_preimage, step, Homeomorph.apply_symm_apply] using huV

end
end HNM.CircleConstruction
