import Submission.Flag7Groups
import Submission.Flag7Checks.G012V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 13, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G013V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 13) 1 = 186266402690666224186653772505275990053769930690017561765586023477265382784 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G013V1
