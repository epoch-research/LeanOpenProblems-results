import Submission.Flag7Groups
import Submission.Flag7Checks.G054V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 4 = -5909218621092519767379105490003118329166661856941699285120734528642286020736 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V4
