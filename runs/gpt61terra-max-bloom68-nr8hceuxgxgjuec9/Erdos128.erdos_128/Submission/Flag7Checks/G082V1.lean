import Submission.Flag7Groups
import Submission.Flag7Checks.G081V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 82, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G082V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 82) 1 = -15813565283430887581960275229215737316903135522852593480854435653886404099072 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G082V1
