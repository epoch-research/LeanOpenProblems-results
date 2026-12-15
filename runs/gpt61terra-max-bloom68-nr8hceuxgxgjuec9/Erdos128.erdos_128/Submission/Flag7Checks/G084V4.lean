import Submission.Flag7Groups
import Submission.Flag7Checks.G083V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 84, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G084V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 84) 4 = 2346678150948721543518598044027731453991036717360664825797062139312974441472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G084V4
