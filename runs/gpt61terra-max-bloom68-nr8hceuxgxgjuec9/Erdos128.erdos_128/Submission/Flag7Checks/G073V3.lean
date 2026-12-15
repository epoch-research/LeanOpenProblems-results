import Submission.Flag7Groups
import Submission.Flag7Checks.G072V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 73, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G073V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 73) 3 = -541935125991825752257552986269908074534765369171067569728663159280755730432 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G073V3
