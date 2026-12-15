import Submission.Flag7Groups
import Submission.Flag7Checks.G035V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 37, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G037V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 37) 0 = 703219102068654155506319462982372118686707113876029614930937647800704695712 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 37) = (11 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 37).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G037V0
