import Submission.Flag7Groups
import Submission.Flag7Checks.G018V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 18, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G018V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 18) 4 = 2525176034141439477533635094924087594699732934245012274141954373195808675552 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G018V4
