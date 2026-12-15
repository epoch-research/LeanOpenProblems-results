import Submission.Flag7Groups
import Submission.Flag7Checks.G071V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 71, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G071V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 71) 5 = -1897428189601824016172837680696023330806527379960765354456544132471773630208 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G071V5
