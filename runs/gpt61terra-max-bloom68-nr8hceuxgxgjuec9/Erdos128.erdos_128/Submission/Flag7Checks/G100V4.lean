import Submission.Flag7Groups
import Submission.Flag7Checks.G100V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 100, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G100V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 100) 4 = -883107425357667756986363761113692002159554238796602453791215523927059856000 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G100V4
