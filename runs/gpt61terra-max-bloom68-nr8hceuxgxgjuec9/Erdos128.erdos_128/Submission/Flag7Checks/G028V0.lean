import Submission.Flag7Groups
import Submission.Flag7Checks.G027V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 28, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G028V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 28) 0 = 1240413983870369069360724149364845612548515703093368779423466537812754085376 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 28) = (2 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 28).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G028V0
