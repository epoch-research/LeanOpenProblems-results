import Submission.Flag7Groups
import Submission.Flag7Checks.G052V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 53, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G053V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 53) 1 = -3665989499863716627028826494573894655474956754199377863988616641057923404672 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G053V1
