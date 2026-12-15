import Submission.Flag7Groups
import Submission.Flag7Checks.G072V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 73, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G073V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 73) 2 = 3120764126825655189747430563231547992979452399396193926256117592257621292544 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G073V2
