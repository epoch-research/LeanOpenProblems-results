import Submission.Flag7Groups
import Submission.Flag7Checks.G098V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 99, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G099V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 99) 2 = -11286129887989446807634166997409841323838855224696865923629486108609520395264 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G099V2
