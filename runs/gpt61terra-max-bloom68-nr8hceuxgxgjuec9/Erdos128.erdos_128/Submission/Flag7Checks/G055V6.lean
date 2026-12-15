import Submission.Flag7Groups
import Submission.Flag7Checks.G055V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 55, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G055V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 55) 6 = 15468044813052266761488055875639404158727652835952439965989409387981845563072 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G055V6
