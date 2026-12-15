import Submission.Flag7Groups
import Submission.Flag7Checks.G040V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 40, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G040V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 40) 4 = 5480781980267554057922288232694273742066472632735631405995788315987050668928 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G040V4
