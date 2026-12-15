import Submission.Flag7Groups
import Submission.Flag7Checks.G096V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 2 = 672591866033573135619741608212321347522053219639086033426072049934976554240 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V2
