import Submission.Flag7Groups
import Submission.Flag7Checks.G016V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 16, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G016V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 16) 5 = -1698234070839370643833023970928457363499953601313407318298632330555913186816 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G016V5
