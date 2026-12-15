import Submission.Flag7Groups
import Submission.Flag7Checks.G102V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 103, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G103V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 103) 3 = 10999821029691610619711299820958532283352049523712688886821628773003716037632 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G103V3
