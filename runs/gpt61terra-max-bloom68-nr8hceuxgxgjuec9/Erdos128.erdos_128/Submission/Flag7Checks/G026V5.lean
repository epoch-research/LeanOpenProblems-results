import Submission.Flag7Groups
import Submission.Flag7Checks.G026V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 26, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G026V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 26) 5 = -525364635542479338663714361674256055434084175753690755541934153389018339712 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G026V5
