import Submission.Flag7Groups
import Submission.Flag7Checks.G078V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 79, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G079V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 79) 2 = -9256786971717253570426305861007692505001746427635027477223407033045897863168 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G079V2
