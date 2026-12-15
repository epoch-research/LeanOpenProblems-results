import Submission.Flag7Groups
import Submission.Flag7Checks.G027V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 28, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G028V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 28) 1 = -2855821400068624133703457943550379302985022513089178409170542335709284043136 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G028V1
