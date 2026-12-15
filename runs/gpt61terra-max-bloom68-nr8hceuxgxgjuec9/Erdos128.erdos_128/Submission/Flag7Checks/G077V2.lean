import Submission.Flag7Groups
import Submission.Flag7Checks.G076V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 2 = 16541690818725695867086024125291265897926765059283164017051931245502949660288 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V2
