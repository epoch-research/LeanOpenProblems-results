import Submission.Flag7Groups
import Submission.Flag7Checks.G050V5

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 51, first-position orbit 1. -/
namespace FiniteFlagAlgebra.Flag7Checks.G051V1
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 51) 1 = 16791505789300722965430084163955535601894595865210457950098614511651513823072 := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G051V1
