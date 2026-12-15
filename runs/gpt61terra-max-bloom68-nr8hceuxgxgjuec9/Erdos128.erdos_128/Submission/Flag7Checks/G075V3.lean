import Submission.Flag7Groups
import Submission.Flag7Checks.G074V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 75, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G075V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 75) 3 = 2968398732606255002091464745521591206788334826757491236365054775254429842688 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G075V3
