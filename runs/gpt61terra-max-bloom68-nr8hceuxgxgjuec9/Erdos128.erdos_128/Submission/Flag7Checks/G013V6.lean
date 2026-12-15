import Submission.Flag7Groups
import Submission.Flag7Checks.G012V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 13, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G013V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 13) 6 = -10720549031782167437812789338715220704527306293609240443087183003564041830400 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G013V6
