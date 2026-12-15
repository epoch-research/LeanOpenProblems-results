import Submission.Flag7Groups
import Submission.Flag7Checks.G086V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 87, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G087V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 87) 2 = -6957764724978271386439792120030485541433790510659613890380232911523348402048 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G087V2
