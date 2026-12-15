import Submission.Flag7Groups
import Submission.Flag7Checks.G103V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 103, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G103V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 103) 4 = 5641458793227138631358242627308042540250411445386367200834360284431191268992 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G103V4
