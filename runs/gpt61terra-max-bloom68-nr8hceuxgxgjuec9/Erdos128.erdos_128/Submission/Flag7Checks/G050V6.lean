import Submission.Flag7Groups
import Submission.Flag7Checks.G050V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 50, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G050V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 50) 6 = 10930359643735366490988936218896272042866638560187670632023354390711911368704 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G050V6
