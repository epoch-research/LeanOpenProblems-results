import Submission.Flag7Groups
import Submission.Flag7Checks.G096V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 97, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G097V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 97) 1 = -7119717609954615543822930756513230162683470879251590342272357852506720053824 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G097V1
