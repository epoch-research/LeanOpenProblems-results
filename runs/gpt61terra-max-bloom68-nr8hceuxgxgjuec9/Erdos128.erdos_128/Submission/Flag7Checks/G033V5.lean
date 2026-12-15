import Submission.Flag7Groups
import Submission.Flag7Checks.G032V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 33, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G033V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 33) 5 = -5900720077947448227663782739416342792403794521948010871986906765911720837632 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G033V5
