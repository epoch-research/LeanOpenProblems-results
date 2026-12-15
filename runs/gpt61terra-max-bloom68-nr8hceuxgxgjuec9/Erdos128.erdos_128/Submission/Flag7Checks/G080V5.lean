import Submission.Flag7Groups
import Submission.Flag7Checks.G080V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 80, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G080V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 80) 5 = -11373298827118028745787233851122644914104152701299107905424853129112350018560 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G080V5
