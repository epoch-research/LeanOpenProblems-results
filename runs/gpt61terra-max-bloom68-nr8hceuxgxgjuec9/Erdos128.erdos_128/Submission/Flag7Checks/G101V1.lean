import Submission.Flag7Groups
import Submission.Flag7Checks.G100V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 101, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G101V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 101) 1 = -6029760059938222416383067250038400994509833187519231772699604767806880240448 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G101V1
