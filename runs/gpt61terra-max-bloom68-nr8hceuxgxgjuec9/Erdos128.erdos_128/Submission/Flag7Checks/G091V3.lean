import Submission.Flag7Groups
import Submission.Flag7Checks.G090V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 91, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G091V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 91) 3 = 4222615733516355450586328142980408542006466021516383885247854075031947918848 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G091V3
