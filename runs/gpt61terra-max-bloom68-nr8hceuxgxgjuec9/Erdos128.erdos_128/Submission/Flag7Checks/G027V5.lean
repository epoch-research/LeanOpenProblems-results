import Submission.Flag7Groups
import Submission.Flag7Checks.G027V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 27, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G027V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 27) 5 = 4531268739291964349899779134238812988999609319857909468652235213066460507264 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G027V5
