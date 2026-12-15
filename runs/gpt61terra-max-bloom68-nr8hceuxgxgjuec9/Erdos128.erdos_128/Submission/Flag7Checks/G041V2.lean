import Submission.Flag7Groups
import Submission.Flag7Checks.G040V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 41, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G041V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 41) 2 = 9036222381661131154449819602145491320769463678735618859560650209013210871488 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G041V2
