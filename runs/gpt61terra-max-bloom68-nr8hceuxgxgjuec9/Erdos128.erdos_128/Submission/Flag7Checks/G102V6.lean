import Submission.Flag7Groups
import Submission.Flag7Checks.G102V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 102, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G102V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 102) 6 = -7486034610528496427086604956645512495424137386746553297681883202363725763072 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G102V6
