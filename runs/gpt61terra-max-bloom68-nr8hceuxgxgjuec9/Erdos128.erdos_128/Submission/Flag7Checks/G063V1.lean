import Submission.Flag7Groups
import Submission.Flag7Checks.G062V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 63, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G063V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 63) 1 = -11191736268370551596754989575120295757674282074554929838780043120446067570176 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G063V1
