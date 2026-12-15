import Submission.Flag7Groups
import Submission.Flag7Checks.G043V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 43, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G043V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 43) 5 = 12257549004075199554319484691819428447265888713854400594609958670514435708256 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G043V5
