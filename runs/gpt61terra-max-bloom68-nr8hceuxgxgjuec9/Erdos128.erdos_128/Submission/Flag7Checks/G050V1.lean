import Submission.Flag7Groups
import Submission.Flag7Checks.G049V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 50, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G050V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 50) 1 = -5741958633778032080901979448835535363756815527865751697940948013474069984896 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G050V1
