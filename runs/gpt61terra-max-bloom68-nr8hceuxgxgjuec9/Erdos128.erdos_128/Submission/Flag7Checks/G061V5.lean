import Submission.Flag7Groups
import Submission.Flag7Checks.G060V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 61, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G061V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 61) 5 = -8191479522790469678532001044227399018013499552633235589654227041415579371392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G061V5
