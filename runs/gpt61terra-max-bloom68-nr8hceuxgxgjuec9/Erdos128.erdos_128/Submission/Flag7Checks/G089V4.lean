import Submission.Flag7Groups
import Submission.Flag7Checks.G088V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 89, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G089V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 89) 4 = -596580977497505968968947807247950701332771481345181330766556243541719721472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G089V4
