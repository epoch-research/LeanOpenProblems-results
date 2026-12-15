import Submission.Flag7Groups

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 1, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G001V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 1) 1 = 0 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G001V1
