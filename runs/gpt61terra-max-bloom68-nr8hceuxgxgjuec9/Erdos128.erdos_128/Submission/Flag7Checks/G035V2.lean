import Submission.Flag7Groups
import Submission.Flag7Checks.G034V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 35, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G035V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 35) 2 = 2531048263142415173526799736595363240831541636070847938945970851998169605152 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G035V2
