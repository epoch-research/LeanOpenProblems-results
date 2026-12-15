import Submission.Flag7Groups
import Submission.Flag7Checks.G010V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 11, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G011V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 11) 4 = -466393956471609693757712632838082968690514147004719963066645661573623338496 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G011V4
