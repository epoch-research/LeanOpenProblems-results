import Submission.Flag7Groups
import Submission.Flag7Checks.G097V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 4 = -6315430360416751696198487326316452456218862589407934179938877509433384361472 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V4
