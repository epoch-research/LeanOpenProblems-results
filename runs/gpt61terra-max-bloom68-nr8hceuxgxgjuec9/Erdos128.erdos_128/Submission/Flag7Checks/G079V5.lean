import Submission.Flag7Groups
import Submission.Flag7Checks.G079V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 79, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G079V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 79) 5 = -946274150155240315432165567965984115709652357227277335466623879380710697344 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G079V5
