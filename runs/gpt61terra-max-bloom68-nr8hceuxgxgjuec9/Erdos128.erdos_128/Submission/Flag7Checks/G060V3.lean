import Submission.Flag7Groups
import Submission.Flag7Checks.G059V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 60, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G060V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 60) 3 = 11532523989126637084826892026693765975940828075365147866548372078950559115392 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G060V3
