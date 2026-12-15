import Submission.Flag7Groups
import Submission.Flag7Checks.G061V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 62, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G062V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 62) 1 = 7845066289709550315077175834805381016568223246811977373661946929341783317824 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G062V1
