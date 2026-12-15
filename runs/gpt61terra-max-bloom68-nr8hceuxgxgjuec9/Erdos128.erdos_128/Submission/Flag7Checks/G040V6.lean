import Submission.Flag7Groups
import Submission.Flag7Checks.G040V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 40, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G040V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 40) 6 = 25156937705972526024256415138859969457662707875868381901824978026965109896192 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G040V6
