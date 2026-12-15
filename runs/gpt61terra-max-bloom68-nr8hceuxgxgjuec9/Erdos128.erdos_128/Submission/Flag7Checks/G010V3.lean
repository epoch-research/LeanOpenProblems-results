import Submission.Flag7Groups
import Submission.Flag7Checks.G009V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 10, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G010V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 10) 3 = -2204436206663793821314497958865741299926531039534098676166452267922801041056 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G010V3
