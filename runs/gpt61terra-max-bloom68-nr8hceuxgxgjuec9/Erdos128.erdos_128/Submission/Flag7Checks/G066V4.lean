import Submission.Flag7Groups
import Submission.Flag7Checks.G065V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 66, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G066V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 66) 4 = 10166341419258876975569829630310643966404528197411713548559231547189212771328 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G066V4
