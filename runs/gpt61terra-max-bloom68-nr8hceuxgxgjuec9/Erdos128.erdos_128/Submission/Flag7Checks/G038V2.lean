import Submission.Flag7Groups
import Submission.Flag7Checks.G037V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 38, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G038V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 38) 2 = -1577437948887143031738811207945743974803418727206216387079541991293425108768 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G038V2
