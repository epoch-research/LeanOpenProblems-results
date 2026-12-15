import Submission.Flag7Groups
import Submission.Flag7Checks.G002V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 3, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G003V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 3) 3 = -2828876271898978100283395512410470432279906306181829063451177621739242182656 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G003V3
