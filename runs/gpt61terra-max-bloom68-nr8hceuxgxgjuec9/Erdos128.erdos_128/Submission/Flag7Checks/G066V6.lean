import Submission.Flag7Groups
import Submission.Flag7Checks.G066V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 66, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G066V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 66) 6 = 6463695860072778531824130210211828546804824758538788619541964233333658496768 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G066V6
