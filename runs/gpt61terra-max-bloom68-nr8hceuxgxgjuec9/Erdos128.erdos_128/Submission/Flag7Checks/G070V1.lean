import Submission.Flag7Groups
import Submission.Flag7Checks.G069V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 70, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G070V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 70) 1 = 6638894431520753014837505346632351504447846734919157574769359266572634802992 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G070V1
