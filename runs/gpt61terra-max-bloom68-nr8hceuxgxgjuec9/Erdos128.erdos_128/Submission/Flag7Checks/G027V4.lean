import Submission.Flag7Groups
import Submission.Flag7Checks.G026V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 27, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G027V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 27) 4 = 1782151960760342742542613626098567585596158008847746714122601680970463985024 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G027V4
