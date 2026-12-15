import Submission.Flag7Groups
import Submission.Flag7Checks.G087V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 87, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G087V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 87) 6 = -5885979967553080281674563068312673490934543758372706829058652147082616156928 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G087V6
