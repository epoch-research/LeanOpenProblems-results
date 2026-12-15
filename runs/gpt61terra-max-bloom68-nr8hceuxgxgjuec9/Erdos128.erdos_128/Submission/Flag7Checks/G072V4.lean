import Submission.Flag7Groups
import Submission.Flag7Checks.G072V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 72, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G072V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 72) 4 = 2361597951187409768701573146264701643352665269436470682679939007598783240960 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G072V4
