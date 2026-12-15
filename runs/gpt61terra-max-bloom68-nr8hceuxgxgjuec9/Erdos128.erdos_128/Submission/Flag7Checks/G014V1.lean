import Submission.Flag7Groups
import Submission.Flag7Checks.G013V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 14, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G014V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 14) 1 = -4489434606142277579869504213934351336132746077115975586013945885265026304896 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G014V1
