import Submission.Flag7Groups
import Submission.Flag7Checks.G063V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 64, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G064V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 64) 5 = -10806814470029945593065288674139736428234510813984627561874391643717297678336 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G064V5
