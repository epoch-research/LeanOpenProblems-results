import Submission.Flag7Groups
import Submission.Flag7Checks.G014V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 14, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G014V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 14) 6 = 9979093869183549300313437721006846684504496640975630461086824781035506760192 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G014V6
