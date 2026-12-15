import Submission.Flag7Groups
import Submission.Flag7Checks.G042V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 42, first-position orbit 3. -/
namespace FiniteFlagAlgebra.Flag7Checks.G042V3
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 42) 3 = -2979219362723022284497031900580749914717531608208400315274547054066323953632 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G042V3
