import Submission.Flag7Groups
import Submission.Flag7Checks.G019V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 19, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G019V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 19) 6 = -5156240375422872745763464723944507923488402817923667057119570625433996205824 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G019V6
