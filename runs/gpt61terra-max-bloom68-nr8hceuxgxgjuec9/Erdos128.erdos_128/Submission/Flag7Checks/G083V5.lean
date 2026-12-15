import Submission.Flag7Groups
import Submission.Flag7Checks.G083V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 83, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G083V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 83) 5 = -3222627586693955272483057519403711285239079576293547386001017512049253737728 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G083V5
