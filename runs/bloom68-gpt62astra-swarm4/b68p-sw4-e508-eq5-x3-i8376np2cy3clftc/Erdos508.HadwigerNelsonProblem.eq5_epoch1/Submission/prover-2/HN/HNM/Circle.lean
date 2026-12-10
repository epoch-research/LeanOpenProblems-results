import Submission.HN.HNM.CircleMeasure
import Submission.HN.HNM.CircleJacobian

/-! # A circle law

The normalized angle law is dominated by the image of real Lebesgue measure under
`t ↦ exp (it)`: one period already gives the law, up to normalization. Taking two
independent parameters therefore reduces the two-step assertion to the planar
Jacobian estimate in `HNM.CircleJacobian`.
-/

open MeasureTheory MeasureTheory.Measure Set
open scoped Real ENNReal

namespace HNM
namespace CircleConstruction
noncomputable section

local instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private def realStep (x : ℝ) : ℂ := step (x : AddCircle (2 * π))

private theorem measurable_realStep : Measurable realStep :=
  continuous_step.measurable.comp AddCircle.measurable_mk'

private theorem stepMeasure_ac : stepMeasure ≪ volume.map realStep := by
  have h : (AddCircle.haarAddCircle : Measure (AddCircle (2 * π))) ≪ volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact absolutelyContinuous_smul (by positivity)
  apply (h.map continuous_step.measurable).trans
  have hm := AddCircle.measurePreserving_mk (2 * π) 0
  rw [← hm.map_eq, Measure.map_map continuous_step.measurable hm.measurable]
  exact Measure.restrict_le_self.absolutelyContinuous.map measurable_realStep

private theorem sum_eq : (fun p : ℂ × ℂ => p.1 + p.2) ∘ Prod.map realStep realStep =
    Complex.measurableEquivRealProd.symm ∘ pairSum := by
  funext p
  apply Complex.ext
  · change (realStep p.1).re + (realStep p.2).re = Real.cos p.1 + Real.cos p.2
    exact congrArg₂ (· + ·) (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_re _)
  · change (realStep p.1).im + (realStep p.2).im = Real.sin p.1 + Real.sin p.2
    exact congrArg₂ (· + ·) (Complex.exp_ofReal_mul_I_im _) (Complex.exp_ofReal_mul_I_im _)

theorem double_ac : (stepMeasure.prod stepMeasure).map (fun p : ℂ × ℂ => p.1 + p.2) ≪ volume := by
  have hsum : Measurable (fun p : ℂ × ℂ => p.1 + p.2) := measurable_fst.add measurable_snd
  apply ((stepMeasure_ac.prod stepMeasure_ac).map hsum).trans
  rw [Measure.map_prod_map _ _ measurable_realStep measurable_realStep,
    Measure.map_map hsum (measurable_realStep.prodMap measurable_realStep),
    sum_eq, ← Measure.volume_eq_prod]
  exact (Complex.volume_preserving_equiv_real_prod.symm.quasiMeasurePreserving.comp
    nonsingular_pairSum).absolutelyContinuous

end
end CircleConstruction

/-- The law of a unit complex step with uniformly distributed angle. -/
noncomputable def circleLaw : CircleLaw where
  σ := CircleConstruction.stepMeasure
  prob := CircleConstruction.prob
  neg := CircleConstruction.neg_preserving
  unit_ae := CircleConstruction.unit_ae
  pos_open := CircleConstruction.pos_open
  double_ac := CircleConstruction.double_ac

end HNM

