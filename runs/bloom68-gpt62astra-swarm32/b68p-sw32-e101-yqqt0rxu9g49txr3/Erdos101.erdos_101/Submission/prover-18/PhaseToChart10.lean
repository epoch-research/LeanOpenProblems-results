import Submission.Scratch7Core.PreparedPhase
import Submission.Scratch7Core.PreparedRuler
import Submission.ChartClosureAPI29

/-! # The single-phase section of the full-plane tangent on a prepared model

No tangent measurability and no phase-zero positivity. The assumption is definitionally
`E101RigidityTarget1.AENumerical A.phaseModel` on the joint phase law, and the conclusion
is the literal f723 input for the original lattice model. -/
namespace Erdos101.Ordinary29
open MeasureTheory ChartClosure29
open E101Susp24 (Phase phase point)
open scoped E101Ord24

theorem Prepared.aeClosed_of_phase_tangent (A : Prepared)
    (h : ∀ᵐ z ∂phase.prod A.law, let D := A.phaseModel.layout.sample z
        FlexLift.SlopeModel (support D) (slope D) (time D)) : AEClosed A.model := by
  obtain ⟨p, hp⟩ := (Measure.ae_ae_of_ae_prod h).exists
  filter_upwards [A.ruler,hp] with x hx ht
  refine ⟨hx, ?_⟩
  let D := A.model.layout.sample x
  change FlexLift.SlopeModel (support D) (slope D) (fun e => time D e - (point p).1) at ht
  intro u d hd
  apply ht u (fun i => d i + (point p).1 * u i)
  intro e
  obtain ⟨u₀,v₀,hv⟩ := hd e
  refine ⟨u₀,v₀,fun i hi => ?_⟩
  change d i + (point p).1 * u i + (time D e - (point p).1) * u i = _
  rw [← hv i hi]; ring

end Erdos101.Ordinary29
