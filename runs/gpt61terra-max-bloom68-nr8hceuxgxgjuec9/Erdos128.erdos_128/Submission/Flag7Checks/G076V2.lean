import Submission.Flag7Groups
import Submission.Flag7Checks.G075V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 76, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G076V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 76) 2 = 36476332835158271486516616642317318418122762581821210805775560996853991429120 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G076V2
