import Submission.Flag7Groups
import Submission.Flag7Checks.G077V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 4 = -9357899155591570594991062202368512590602619179762823037814394210736263851392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V4
