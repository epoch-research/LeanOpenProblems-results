import Submission.Flag7Groups
import Submission.Flag7Checks.G046V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 47, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G047V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 47) 1 = -11412473476920760341377692912474192018762494759802359614127588619640229409024 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G047V1
