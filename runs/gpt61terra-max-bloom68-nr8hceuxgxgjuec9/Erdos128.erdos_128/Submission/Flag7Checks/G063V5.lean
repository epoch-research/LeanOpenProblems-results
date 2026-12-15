import Submission.Flag7Groups
import Submission.Flag7Checks.G063V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 63, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G063V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 63) 5 = -4337597754047572243084930520539517484672699423344567602171274931648810755328 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G063V5
