import Submission.Flag7Groups
import Submission.Flag7Checks.G097V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 99, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G099V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 99) 1 = -975314886866148173123638751550480543607489972440216203908022723047364042112 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G099V1
