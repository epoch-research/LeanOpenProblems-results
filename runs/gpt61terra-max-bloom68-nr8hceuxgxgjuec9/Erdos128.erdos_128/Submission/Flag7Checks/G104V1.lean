import Submission.Flag7Groups
import Submission.Flag7Checks.G103V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 104, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G104V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 104) 1 = 863763606983047504136012262752212168161195478549995760716872385283575019008 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G104V1
