import Submission.Flag7Groups
import Submission.Flag7Checks.G094V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 95, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G095V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 95) 2 = -23458797213641020787140704309375216804875593882182735928817557077740236921344 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G095V2
