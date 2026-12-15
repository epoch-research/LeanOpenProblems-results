import Submission.Flag7Groups
import Submission.Flag7Checks.G052V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 52, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G052V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 52) 3 = -4233119714013649178080657029576781274560710518233885209748279695333062925792 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G052V3
