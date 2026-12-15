import Submission.Flag7Groups
import Submission.Flag7Checks.G071V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 72, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G072V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 72) 1 = 1426773056069435849498919362805320358659492657846400334812189657085914131040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G072V1
