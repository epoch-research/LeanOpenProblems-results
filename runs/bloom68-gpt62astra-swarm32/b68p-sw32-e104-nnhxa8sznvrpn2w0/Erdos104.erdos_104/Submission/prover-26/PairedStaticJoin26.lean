import Submission.PairedStatic18
import Submission.TwinRich31
import Submission.ThreeSupported104
import Submission.PairedEndsSameLine104

/-! # The paired clean estimate from the packet inverse, three-support estimate, and same-line bound -/

namespace Erdos104.PairedStages

/-- The paired clean estimate on the original marks. -/
theorem pairedCleanEstimate : PairedTransfer.PairedCleanEstimate :=
  paired_of_inputs TwinRich31.inverse ESCapture.ThreeSupport.three_supported PairedEnds.sameLineMarks

end Erdos104.PairedStages
