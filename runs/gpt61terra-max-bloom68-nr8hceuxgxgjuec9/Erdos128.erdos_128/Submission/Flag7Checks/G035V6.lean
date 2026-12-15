import Submission.Flag7Groups
import Submission.Flag7Checks.G035V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 35, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G035V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 35) 6 = -1413926007080853529582596300388692648491666471840733102817149790512933595328 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G035V6
