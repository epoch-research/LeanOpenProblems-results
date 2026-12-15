import Submission.Flag7Groups
import Submission.Flag7Checks.G104V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 105, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G105V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 105) 1 = -6999577579536167091125546556642106956793738620164291575507011718754503288128 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G105V1
