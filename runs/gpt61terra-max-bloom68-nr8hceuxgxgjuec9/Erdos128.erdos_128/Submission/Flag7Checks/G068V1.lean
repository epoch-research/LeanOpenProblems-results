import Submission.Flag7Groups
import Submission.Flag7Checks.G067V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 68, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G068V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 68) 1 = 4699785954035735520895129529407847554487281556646289200054702200505432026400 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G068V1
