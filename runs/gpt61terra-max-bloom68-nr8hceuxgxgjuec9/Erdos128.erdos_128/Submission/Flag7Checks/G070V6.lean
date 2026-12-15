import Submission.Flag7Groups
import Submission.Flag7Checks.G070V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 70, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G070V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 70) 6 = -6690216693487621529206373317781198849201288317370954892495961597572217035648 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G070V6
