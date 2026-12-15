import Submission.Flag7Groups
import Submission.Flag7Checks.G046V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 47, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G047V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 47) 2 = 14684211394755300974574623990759188418121159522194665750432950320113684318624 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G047V2
