import Submission.Flag7Groups
import Submission.Flag7Checks.G059V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 59, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G059V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 59) 6 = -2244740044235660229651089572414154126597207591088543073807482237886766102784 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G059V6
