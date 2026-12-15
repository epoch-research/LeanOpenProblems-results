import Submission.Flag7Groups
import Submission.Flag7Checks.G104V1

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 105, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G105V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 105) 0 = -6602797583720879877021089603030047407686130115048523588004820958351182943616 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 105) = (-4 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 105).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G105V0
