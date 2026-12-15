import Submission.Flag7Groups
import Submission.Flag7Checks.G031V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 32, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G032V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 32) 3 = 3057950253944744307751440739271988571525022735521698833755906574489090658240 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G032V3
