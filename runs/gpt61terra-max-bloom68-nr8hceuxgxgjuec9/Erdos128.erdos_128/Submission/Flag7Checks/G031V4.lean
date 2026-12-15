import Submission.Flag7Groups
import Submission.Flag7Checks.G030V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 31, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G031V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 31) 4 = 17008884500304030744485645702227889103133098603682988042677567722472681242624 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G031V4
