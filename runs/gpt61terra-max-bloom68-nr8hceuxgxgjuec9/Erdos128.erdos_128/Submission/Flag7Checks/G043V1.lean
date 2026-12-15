import Submission.Flag7Groups
import Submission.Flag7Checks.G042V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 43, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G043V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 43) 1 = -14869331665199401004156553700285318882239829421418131565147130933666131729312 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G043V1
