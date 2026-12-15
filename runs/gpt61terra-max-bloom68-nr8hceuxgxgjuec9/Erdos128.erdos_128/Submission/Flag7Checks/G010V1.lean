import Submission.Flag7Groups
import Submission.Flag7Checks.G009V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 10, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G010V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 10) 1 = 859423208646427158714740529592829811396614225495630187877962632945293253280 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G010V1
