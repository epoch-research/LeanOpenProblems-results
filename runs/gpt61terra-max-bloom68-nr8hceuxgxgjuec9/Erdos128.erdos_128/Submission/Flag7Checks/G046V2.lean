import Submission.Flag7Groups
import Submission.Flag7Checks.G045V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 46, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G046V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 46) 2 = 6256843422570201713882426517757505235490130065907503210867026531453115748800 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G046V2
