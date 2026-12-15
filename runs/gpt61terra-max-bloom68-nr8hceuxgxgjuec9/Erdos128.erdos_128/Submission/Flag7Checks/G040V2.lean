import Submission.Flag7Groups
import Submission.Flag7Checks.G039V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 40, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G040V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 40) 2 = -7937695637495980627226533381916981251573681078924359791571193490091017826592 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G040V2
