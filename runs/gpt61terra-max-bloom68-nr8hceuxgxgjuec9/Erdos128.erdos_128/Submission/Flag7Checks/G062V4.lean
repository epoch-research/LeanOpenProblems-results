import Submission.Flag7Groups
import Submission.Flag7Checks.G061V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 62, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G062V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 62) 4 = -15399745445557948195655063586652288664468166756741016068368121909461607191040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G062V4
