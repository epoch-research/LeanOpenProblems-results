import Submission.Flag7Groups
import Submission.Flag7Checks.G007V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 8, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G008V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 8) 1 = -1965693641554699151106460945822544154409900139347710204027450898991649438720 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G008V1
