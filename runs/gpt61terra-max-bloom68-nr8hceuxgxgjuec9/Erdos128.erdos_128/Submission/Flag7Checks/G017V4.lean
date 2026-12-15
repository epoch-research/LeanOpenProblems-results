import Submission.Flag7Groups
import Submission.Flag7Checks.G016V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 17, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G017V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 17) 4 = 10657628423749064993478862438339202191140975208239771017462010044567755250304 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G017V4
