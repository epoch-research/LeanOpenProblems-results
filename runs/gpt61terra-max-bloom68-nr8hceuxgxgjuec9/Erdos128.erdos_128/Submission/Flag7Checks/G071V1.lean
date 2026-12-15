import Submission.Flag7Groups
import Submission.Flag7Checks.G070V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 71, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G071V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 71) 1 = -6806773018052476124826444837684960651793351150969660764877103432545776751296 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G071V1
