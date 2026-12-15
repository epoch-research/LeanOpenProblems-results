import Submission.Flag7Groups
import Submission.Flag7Checks.G003V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 4, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G004V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 4) 4 = 5995612293312538911378398371151921070256420215923628926264125059419031994368 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G004V4
