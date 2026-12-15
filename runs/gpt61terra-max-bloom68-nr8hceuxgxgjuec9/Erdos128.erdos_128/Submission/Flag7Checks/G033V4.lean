import Submission.Flag7Groups
import Submission.Flag7Checks.G032V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 33, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G033V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 33) 4 = 12409949109302272432481264231968120624127019292122312779205061720574717800704 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G033V4
