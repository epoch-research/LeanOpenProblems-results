import Submission.Flag7Groups
import Submission.Flag7Checks.G097V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 6 = -162428978984129022374584819454589587017765200587447478363730293808993588320 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V6
