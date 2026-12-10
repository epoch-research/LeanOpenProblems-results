import Submission.PreparedReduction18
import Submission.Unframe3
import Submission.StageJoint1
import Submission.E101ArithmeticEnd23

/-! # Four-point lines in the real plane

Apply stationary tangent rigidity on the suspended prepared core. Descent to the
integer core would produce a cap-preserving arithmetic overlay, excluded by the
arithmetic terminal theorem. -/
namespace Erdos101.FinalAssembly18
open Asymptotics Filter MeasureTheory Ordinary29
open scoped E101Ord24

/-- Finite conclusion, using both the analytic and the arithmetic exclusions. -/
theorem bound :
    (fun n => (E101FrontData.numLinesWithFourPointMax n : ℝ)) =o[atTop] (fun n => (n:ℝ)^2) := by
  apply PreparedReduction18.of_tangent_and_no_overlay
  · intro A
    let := A.phase_ergodic
    exact Unframe3.numerical_of_ruler E101StageJoint1.calibrated.framed A.phaseModel
      (A.phase_ruler A.ruler) A.pos A.phase_rate (ae_of_all _ fun z => (A.phase_connected z).root)
  · intro A r K _ _ D
    exact SyncTerminal.no_overlay A.model D (ae_of_all _ fun x => (A.connected x).root)

end Erdos101.FinalAssembly18
