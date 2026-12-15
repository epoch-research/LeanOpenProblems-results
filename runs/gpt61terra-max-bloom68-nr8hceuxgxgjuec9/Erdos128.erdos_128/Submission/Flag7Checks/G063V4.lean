import Submission.Flag7Groups
import Submission.Flag7Checks.G062V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 63, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G063V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 63) 4 = 33185093484700428214291868381863817829142511265244789160109658849264911871488 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G063V4
