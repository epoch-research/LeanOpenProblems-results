import Submission.Flag7Groups
import Submission.Flag7Checks.G025V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 26, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G026V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 26) 4 = -3962631615607553627459744860654965198748371448286980284845286904649453572864 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G026V4
