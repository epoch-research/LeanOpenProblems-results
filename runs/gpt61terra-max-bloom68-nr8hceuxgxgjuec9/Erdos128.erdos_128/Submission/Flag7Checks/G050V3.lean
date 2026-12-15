import Submission.Flag7Groups
import Submission.Flag7Checks.G049V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 50, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G050V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 50) 3 = 1005649921080766806159514400078305438033411212136324517325998573920995100032 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G050V3
