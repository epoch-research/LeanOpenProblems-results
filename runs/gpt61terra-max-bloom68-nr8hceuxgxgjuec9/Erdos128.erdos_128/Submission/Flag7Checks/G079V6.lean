import Submission.Flag7Groups
import Submission.Flag7Checks.G079V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 79, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G079V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 79) 6 = 15965690030223119304651359017718822704095729725445944999044023057052353134976 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G079V6
