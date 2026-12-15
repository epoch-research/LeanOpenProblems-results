import Submission.Flag7Groups
import Submission.Flag7Checks.G041V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 42, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G042V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 42) 1 = -10919428341111785378152368260398247193169465151427409003570774334975403610496 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G042V1
