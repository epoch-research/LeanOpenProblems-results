import Submission.Flag7Groups
import Submission.Flag7Checks.G048V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 49, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G049V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 49) 3 = -2330086350157586918174538111664488147264497810219691540822568142312753074176 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G049V3
