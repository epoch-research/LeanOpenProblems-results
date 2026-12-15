import Submission.Flag7Groups
import Submission.Flag7Checks.G102V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 103, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G103V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 103) 1 = -8296601616661316466645720296477006949489000590596391126905071936502511976000 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G103V1
