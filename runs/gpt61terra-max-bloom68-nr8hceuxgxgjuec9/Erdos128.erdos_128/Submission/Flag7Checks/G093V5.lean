import Submission.Flag7Groups
import Submission.Flag7Checks.G093V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 93, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G093V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 93) 5 = -2574365145505956393637369176555118924183696197931565509749959142439804483056 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G093V5
