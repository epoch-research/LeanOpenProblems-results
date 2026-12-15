import Submission.Flag7Groups
import Submission.Flag7Checks.G101V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 102, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G102V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 102) 1 = 341223638925547361868994782727889110942210395030039034702757821407748349184 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G102V1
