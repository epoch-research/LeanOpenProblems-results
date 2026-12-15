import Submission.Flag7Groups
import Submission.Flag7Checks.G069V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 69, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G069V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 69) 6 = 14393938867582861446417329438660735062871371848650337303656866279560317113344 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G069V6
