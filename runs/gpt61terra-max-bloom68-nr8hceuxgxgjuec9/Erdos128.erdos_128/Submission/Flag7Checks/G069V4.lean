import Submission.Flag7Groups
import Submission.Flag7Checks.G069V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 69, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G069V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 69) 4 = -2172357332183279848504078154790827433227007618883426502403356807928039704256 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G069V4
