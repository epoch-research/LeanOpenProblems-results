import Submission.Flag7Groups
import Submission.Flag7Checks.G053V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 53, first-position orbit 5. -/
namespace FiniteFlagAlgebra.Flag7Checks.G053V5
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 53) 5 = -10362332903434319684875500600795257080343994250341197266858574094435324902016 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G053V5
