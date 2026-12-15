import Submission.Flag7Groups
import Submission.Flag7Checks.G044V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 44, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G044V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 44) 5 = -9274088218183676331394282826309484877146627312614976614567623838421576673440 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G044V5
