import Submission.Flag7Groups
import Submission.Flag7Checks.G020V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 21, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G021V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 21) 1 = -358522455182088167019783245518788216747981814999698622448689860969602076576 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G021V1
