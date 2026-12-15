import Submission.Flag7Groups
import Submission.Flag7Checks.G033V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 34, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G034V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 34) 5 = 11506167421775261156293327166865473897256265567105437600150645124070927212800 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G034V5
