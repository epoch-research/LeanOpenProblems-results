import Submission.Flag7Groups
import Submission.Flag7Checks.G078V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 79, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G079V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 79) 4 = 18014707209678449053425279696807651917675809664746745941593505356736844737536 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G079V4
