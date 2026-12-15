import Submission.Flag7Groups
import Submission.Flag7Checks.G074V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 74, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G074V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 74) 5 = 8587326420329719880591781882123376208567994513652214139043033600016990838528 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G074V5
