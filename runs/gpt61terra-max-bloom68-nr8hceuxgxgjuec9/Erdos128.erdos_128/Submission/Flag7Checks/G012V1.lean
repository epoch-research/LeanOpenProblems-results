import Submission.Flag7Groups
import Submission.Flag7Checks.G011V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 12, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G012V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 12) 1 = -956840020307526451688912178427626756459679709788182240404392415611170781408 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G012V1
