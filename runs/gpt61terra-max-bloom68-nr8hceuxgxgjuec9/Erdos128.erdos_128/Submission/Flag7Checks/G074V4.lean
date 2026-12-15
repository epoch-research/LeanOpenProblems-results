import Submission.Flag7Groups
import Submission.Flag7Checks.G073V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 74, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G074V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 74) 4 = 17221683753339285551740659129381324601170113426852925162174749147147847254016 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G074V4
