import Submission.Flag7Groups
import Submission.Flag7Checks.G015V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 16, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G016V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 16) 3 = 913758370250589754951606502850254260253665221911353239745721569042725088128 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G016V3
