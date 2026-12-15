import Submission.Flag7Groups
import Submission.Flag7Checks.G038V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 38, first-position orbit 4. -/
namespace FiniteFlagAlgebra.Flag7Checks.G038V4
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 38) 4 = 5921197093087840666446114147999269601801176750822613243569020538366558268528 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G038V4
