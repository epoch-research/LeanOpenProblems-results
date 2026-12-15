import Submission.Flag7Groups
import Submission.Flag7Checks.G060V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 60, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G060V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 60) 4 = 5253919883456110605802103134197817298569725993929748432126617299024438512768 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G060V4
