import Submission.Flag7Groups
import Submission.Flag7Checks.G075V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 76, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G076V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 76) 5 = -22776450023800805115668629582307080182365909922477242217735348041353365909504 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G076V5
