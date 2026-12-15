import Submission.Flag7Groups
import Submission.Flag7Checks.G100V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 101, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G101V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 101) 2 = -5999785110397669709443727040605512106602038258746924856857300990066344001088 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G101V2
