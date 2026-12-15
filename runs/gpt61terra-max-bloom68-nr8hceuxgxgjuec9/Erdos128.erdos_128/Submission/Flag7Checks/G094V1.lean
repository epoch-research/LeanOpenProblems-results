import Submission.Flag7Groups
import Submission.Flag7Checks.G093V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 94, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G094V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 94) 1 = 32391809095749956606283944421408388943110681981986223625167731358128199065600 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G094V1
