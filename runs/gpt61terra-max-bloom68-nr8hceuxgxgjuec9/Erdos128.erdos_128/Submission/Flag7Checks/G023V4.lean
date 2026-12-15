import Submission.Flag7Groups
import Submission.Flag7Checks.G022V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 23, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G023V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 23) 4 = -1123306462487233639380078134479597442015823938243790200772221840830389925248 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G023V4
