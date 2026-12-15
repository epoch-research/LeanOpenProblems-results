import Submission.Flag7Groups
import Submission.Flag7Checks.G054V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 55, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G055V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 55) 1 = -7194013571454254967810042498931222073560973888791419229518670872457000552592 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G055V1
