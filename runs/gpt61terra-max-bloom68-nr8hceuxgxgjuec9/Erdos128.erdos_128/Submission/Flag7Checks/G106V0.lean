import Submission.Flag7Groups
import Submission.Flag7Checks.G105V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 106, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G106V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 106) 0 = -7832294383340553875782680247520153559950522086617259865312949828999227572224 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 106) = (93 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 106).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G106V0
