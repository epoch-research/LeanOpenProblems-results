import Submission.Flag7Groups
import Submission.Flag7Checks.G081V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 81, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G081V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 81) 6 = -4051149277150785627225728226004590743026783293704851429396783936562278969344 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G081V6
