import Submission.Flag7Groups
import Submission.Flag7Checks.G050V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 50, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G050V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 50) 5 = -6629435838377112956630096263908269910189495640664071393698372154158601947648 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G050V5
