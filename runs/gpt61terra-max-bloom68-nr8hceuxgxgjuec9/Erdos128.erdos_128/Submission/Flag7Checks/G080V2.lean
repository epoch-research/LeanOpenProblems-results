import Submission.Flag7Groups
import Submission.Flag7Checks.G079V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 80, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G080V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 80) 2 = -1132004690715247618272242739873080479587501436739644293638527446887058094848 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G080V2
