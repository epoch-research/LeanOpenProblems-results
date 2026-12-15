import Submission.Flag7Groups
import Submission.Flag7Checks.G053V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 53, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G053V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 53) 6 = 3762750622554431217970110253206818561715522423324399606241881496908339315840 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G053V6
