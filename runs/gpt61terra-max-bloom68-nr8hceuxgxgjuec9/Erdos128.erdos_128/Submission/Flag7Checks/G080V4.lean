import Submission.Flag7Groups
import Submission.Flag7Checks.G079V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 80, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G080V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 80) 4 = 25439082815464775014446708227290155415353352914538995341931502333135237859328 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G080V4
