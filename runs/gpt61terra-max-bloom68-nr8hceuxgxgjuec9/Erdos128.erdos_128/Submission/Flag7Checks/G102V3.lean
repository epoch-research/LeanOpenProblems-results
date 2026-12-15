import Submission.Flag7Groups
import Submission.Flag7Checks.G101V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 102, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G102V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 102) 3 = 5052049690429381590757602146787944425857136717975675402790483779896601260288 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G102V3
