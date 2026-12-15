import Submission.Flag7Groups
import Submission.Flag7Checks.G029V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 30, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G030V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 30) 0 = -1736075146516674038255984756740360073541347934714234928913385795149444402944 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 30) = (1 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 30).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G030V0
