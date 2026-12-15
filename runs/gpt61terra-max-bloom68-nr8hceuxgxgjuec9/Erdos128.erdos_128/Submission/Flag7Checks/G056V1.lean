import Submission.Flag7Groups
import Submission.Flag7Checks.G055V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 56, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G056V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 56) 1 = 2101061331878464350226789636464743857167182822377689431555991205728528543744 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G056V1
