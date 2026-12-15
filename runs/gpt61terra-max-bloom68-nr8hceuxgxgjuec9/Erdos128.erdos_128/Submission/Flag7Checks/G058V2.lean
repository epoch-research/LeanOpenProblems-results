import Submission.Flag7Groups
import Submission.Flag7Checks.G057V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 58, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G058V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 58) 2 = -11539528892802263125063108982143556929915463544708018371703212245409027640976 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G058V2
