import Submission.Flag7Groups
import Submission.Flag7Checks.G025V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 26, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G026V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 26) 2 = 5423346787732227911758531268764680933482960610356092692523789029971755607392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G026V2
