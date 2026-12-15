import Submission.Flag7Groups
import Submission.Flag7Checks.G017V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 18, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G018V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 18) 2 = -73826974056483891980020321626817595893236340365068724510003419452047103264 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G018V2
