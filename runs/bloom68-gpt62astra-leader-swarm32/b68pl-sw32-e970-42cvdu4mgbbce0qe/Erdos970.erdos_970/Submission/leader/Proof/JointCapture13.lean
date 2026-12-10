import Submission.Proof.Left22
import Submission.Proof.Right18
import Submission.Proof.FinalFaces13

/-! # A uniform captured host on every violating signed row -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.JointCapture13
open Real

theorem verified : ∃ β > (0:ℝ), 4 < β*(log 2+1/2) ∧
    ∃ d > (0:ℝ), ∃ κ > (0:ℝ), Origin13.Catches β d κ :=
  Face13.captures Left22.capture Right18.sealed

end Erdos970.JointCapture13
