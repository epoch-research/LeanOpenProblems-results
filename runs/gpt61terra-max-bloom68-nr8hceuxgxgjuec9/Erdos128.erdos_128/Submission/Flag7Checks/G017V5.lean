import Submission.Flag7Groups
import Submission.Flag7Checks.G016V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 17, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G017V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 17) 5 = 5386011596570704042539811243903506008671547525312774347432112686837206802560 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G017V5
