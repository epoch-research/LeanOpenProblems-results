import Submission.Flag7Groups
import Submission.Flag7Checks.G037V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 38, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G038V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 38) 3 = -2004698211890693252325112552649296531761264276340388170249479965388166918976 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G038V3
