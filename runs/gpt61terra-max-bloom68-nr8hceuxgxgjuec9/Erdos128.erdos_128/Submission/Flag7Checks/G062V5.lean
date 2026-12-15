import Submission.Flag7Groups
import Submission.Flag7Checks.G062V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 62, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G062V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 62) 5 = 5217552619540448311530494708079070255603272956926520609573254900406711255040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G062V5
