import Submission.Flag7Groups
import Submission.Flag7Checks.G043V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 1 = 5951164347674719403623823877729537096168032492357759236264442162053990977312 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V1
