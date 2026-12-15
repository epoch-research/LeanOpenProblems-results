import Submission.Flag7Groups
import Submission.Flag7Checks.G077V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 5 = -3881009964617518754528777107058650932832859856820484479927990485401780203008 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V5
