import Submission.Flag7Groups
import Submission.Flag7Checks.G045V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 46, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G046V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 46) 1 = -16724927055607551530016463352400108746114853899262974082999321817559105578864 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G046V1
