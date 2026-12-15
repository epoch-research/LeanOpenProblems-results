import Submission.Flag7Groups
import Submission.Flag7Checks.G099V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 99, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G099V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 99) 3 = -10186683730312043817481769996222546554441072638781442729397498006923458796736 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G099V3
