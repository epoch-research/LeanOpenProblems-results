import Submission.Flag7Groups
import Submission.Flag7Checks.G043V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 43, first-position orbit 6. -/
namespace FiniteFlagAlgebra.Flag7Checks.G043V6
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 43) 6 = 6068931846495230704813477858335423865176060340876999355300771805759760308480 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G043V6
