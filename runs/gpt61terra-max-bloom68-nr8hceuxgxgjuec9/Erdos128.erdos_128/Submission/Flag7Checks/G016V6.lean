import Submission.Flag7Groups
import Submission.Flag7Checks.G016V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 16, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G016V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 16) 6 = 3113730683405056757261946225993329790843982105103989126409840503371429572736 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G016V6
