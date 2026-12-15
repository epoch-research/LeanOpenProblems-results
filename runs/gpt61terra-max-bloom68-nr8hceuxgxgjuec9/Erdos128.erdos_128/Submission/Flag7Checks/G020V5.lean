import Submission.Flag7Groups
import Submission.Flag7Checks.G019V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 20, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G020V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 20) 5 = -10487106377911925748644874994492120434361293443256477100261069715724470585472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G020V5
