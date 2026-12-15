import Submission.Flag7Groups
import Submission.Flag7Checks.G063V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 64, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G064V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 64) 1 = 4335403409315920828623417563899731830211155719041728028420890593064521133184 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G064V1
