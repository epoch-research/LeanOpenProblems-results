import Submission.Flag7Groups
import Submission.Flag7Checks.G052V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 53, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G053V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 53) 3 = 11160675067349771391179328247658598127429033988291189855614552909653566247168 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G053V3
