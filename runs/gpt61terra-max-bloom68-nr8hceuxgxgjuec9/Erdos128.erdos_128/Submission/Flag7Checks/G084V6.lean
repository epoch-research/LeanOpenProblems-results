import Submission.Flag7Groups
import Submission.Flag7Checks.G083V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 84, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G084V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 84) 6 = -137117850382352421322229481004320513422630686269384576277163772825302462976 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G084V6
