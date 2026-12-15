import Submission.Flag7Groups
import Submission.Flag7Checks.G020V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 21, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G021V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 21) 2 = 2411617624760247845762236518613144481508323203867765137115183919413735003712 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G021V2
