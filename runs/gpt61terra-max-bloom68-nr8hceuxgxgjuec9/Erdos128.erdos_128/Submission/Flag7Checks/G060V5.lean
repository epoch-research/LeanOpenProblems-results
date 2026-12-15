import Submission.Flag7Groups
import Submission.Flag7Checks.G060V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 60, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G060V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 60) 5 = 7430273010649096754045943410793508470140710797203894538516232514901321225600 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G060V5
