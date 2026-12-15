import Submission.Flag7Groups
import Submission.Flag7Checks.G036V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 37, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G037V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 37) 1 = 4752329103129921986882783911398539880102965014257133197734229386992557835456 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G037V1
