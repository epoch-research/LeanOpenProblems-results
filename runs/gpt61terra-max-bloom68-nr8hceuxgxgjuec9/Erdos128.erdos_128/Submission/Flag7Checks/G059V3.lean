import Submission.Flag7Groups
import Submission.Flag7Checks.G058V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 3 = -1807813358315463105294229322160767935696376548412383112873064681455991026720 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V3
