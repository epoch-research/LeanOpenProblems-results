import Submission.Flag7Groups
import Submission.Flag7Checks.G059V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 5 = 299122296033605288207131344984386852006184886774183596768209148201832714752 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V5
