import Submission.Flag7Groups
import Submission.Flag7Checks.G012V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 12, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G012V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 12) 6 = -1936862592033558055252558977621582031658656070985642060661942771252970252928 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G012V6
