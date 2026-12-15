import Submission.Flag7Groups
import Submission.Flag7Checks.G014V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 15, first-position orbit 2. -/
namespace FiniteFlagAlgebra.Flag7Checks.G015V2
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 15) 2 = 5930803711365486617421804436848856799413316151777683265502605960893516493824 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G015V2
