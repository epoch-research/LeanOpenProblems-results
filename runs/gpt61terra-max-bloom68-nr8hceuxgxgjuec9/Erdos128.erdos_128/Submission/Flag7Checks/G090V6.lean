import Submission.Flag7Groups
import Submission.Flag7Checks.G090V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 90, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G090V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 90) 6 = 7372631935675836838967992147833498311697169991025749715279742900060760911104 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G090V6
