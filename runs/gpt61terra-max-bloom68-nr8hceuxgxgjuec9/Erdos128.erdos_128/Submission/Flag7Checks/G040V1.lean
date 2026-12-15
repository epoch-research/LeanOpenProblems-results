import Submission.Flag7Groups
import Submission.Flag7Checks.G039V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 40, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G040V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 40) 1 = -6098237519842541926687000352765131147932482400901661276146142339711166450848 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G040V1
