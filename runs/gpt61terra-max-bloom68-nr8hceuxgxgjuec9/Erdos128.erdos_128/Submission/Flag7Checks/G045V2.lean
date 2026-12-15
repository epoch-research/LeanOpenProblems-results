import Submission.Flag7Groups
import Submission.Flag7Checks.G044V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 45, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G045V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 45) 2 = 8805928673657176239977656822308655378189888033838285816024850736374837391040 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G045V2
