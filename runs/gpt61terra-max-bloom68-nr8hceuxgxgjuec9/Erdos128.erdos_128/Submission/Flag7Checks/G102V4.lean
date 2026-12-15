import Submission.Flag7Groups
import Submission.Flag7Checks.G102V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 102, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G102V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 102) 4 = 6798930503894690832880424055381161915922769948053885866304789461906557063040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G102V4
