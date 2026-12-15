import Submission.Flag7Groups
import Submission.Flag7Checks.G009V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 9, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G009V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 9) 6 = 1211276513121318363651894013179127667712809854322353995320167113104731789056 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G009V6
