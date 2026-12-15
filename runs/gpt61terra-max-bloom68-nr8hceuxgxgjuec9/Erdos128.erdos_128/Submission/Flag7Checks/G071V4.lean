import Submission.Flag7Groups
import Submission.Flag7Checks.G070V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 71, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G071V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 71) 4 = -214459877933285757451223774612809905874742500565289336012764804587922647680 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G071V4
