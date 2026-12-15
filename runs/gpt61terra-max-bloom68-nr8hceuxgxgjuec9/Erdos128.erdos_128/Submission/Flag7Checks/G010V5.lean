import Submission.Flag7Groups
import Submission.Flag7Checks.G010V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 10, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G010V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 10) 5 = 8817947148381413323806839908174441518258072345175795003720773203751471169472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G010V5
