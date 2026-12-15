import Submission.Flag7Groups
import Submission.Flag7Checks.G022V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 22, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G022V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 22) 6 = 7617074931658259141049551691541166235630751646392593242011194493093840361472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G022V6
