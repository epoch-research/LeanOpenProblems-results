import Submission.Flag7Groups
import Submission.Flag7Checks.G099V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 100, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G100V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 100) 2 = -8212770213125608476535968790364268530427227341126764465567722602332569862144 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G100V2
