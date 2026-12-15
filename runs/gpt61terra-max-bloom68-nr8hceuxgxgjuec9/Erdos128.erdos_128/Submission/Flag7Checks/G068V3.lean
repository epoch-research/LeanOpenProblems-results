import Submission.Flag7Groups
import Submission.Flag7Checks.G067V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 68, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G068V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 68) 3 = 3170303816838758892283616885199831283254959826110102474873822241410800490496 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G068V3
