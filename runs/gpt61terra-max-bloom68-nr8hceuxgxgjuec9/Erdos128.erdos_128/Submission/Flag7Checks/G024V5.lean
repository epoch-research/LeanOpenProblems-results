import Submission.Flag7Groups
import Submission.Flag7Checks.G023V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 24, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G024V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 24) 5 = 24663098256500088304807604100759320664444224838433663933136764791387148848768 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G024V5
