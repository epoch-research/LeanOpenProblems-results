import Submission.Flag7Groups
import Submission.Flag7Checks.G036V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 37, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G037V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 37) 2 = 54535029039605211433080123528130571546710416580577979791309068875225025600 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G037V2
