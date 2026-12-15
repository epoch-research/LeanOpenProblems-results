import Submission.Flag7Groups
import Submission.Flag7Checks.G008V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 9, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G009V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 9) 3 = 993828189119453862224321217738654325422732540973861838277739521479573903360 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G009V3
