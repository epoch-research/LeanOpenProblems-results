import Submission.Flag7Groups
import Submission.Flag7Checks.G026V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 27, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G027V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 27) 3 = -1314145315813707498119215639266920249723756408772708712472545661414888258304 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G027V3
