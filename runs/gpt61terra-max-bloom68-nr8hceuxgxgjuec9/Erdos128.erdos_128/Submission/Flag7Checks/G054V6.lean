import Submission.Flag7Groups
import Submission.Flag7Checks.G054V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 54, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G054V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 54) 6 = -4347461243145822167055051811553388004515360949930669606679324035374821024256 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G054V6
