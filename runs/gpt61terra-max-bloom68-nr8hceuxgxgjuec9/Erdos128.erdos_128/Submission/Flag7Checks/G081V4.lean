import Submission.Flag7Groups
import Submission.Flag7Checks.G081V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 81, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G081V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 81) 4 = -223524011113477353122226686032183726881026787940638325109109635224335820800 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G081V4
