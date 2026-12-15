import Submission.Flag7Groups
import Submission.Flag7Checks.G029V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 29, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G029V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 29) 6 = -4664935865789494104653914438104810892798267160948632742552306586756015159552 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G029V6
