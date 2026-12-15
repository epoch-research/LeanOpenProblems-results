import Submission.Flag7Groups
import Submission.Flag7Checks.G074V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 75, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G075V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 75) 2 = -2241593167046810923758693403869267042888395186480879266545772628475042680448 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G075V2
