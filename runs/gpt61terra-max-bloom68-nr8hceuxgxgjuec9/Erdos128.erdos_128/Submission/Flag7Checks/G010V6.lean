import Submission.Flag7Groups
import Submission.Flag7Checks.G010V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 10, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G010V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 10) 6 = 5537558774359258139251517479515735161110261082719743562551833205455350497792 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G010V6
