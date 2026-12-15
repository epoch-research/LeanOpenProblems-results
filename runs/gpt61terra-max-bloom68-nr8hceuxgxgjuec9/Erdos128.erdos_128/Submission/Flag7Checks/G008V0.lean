import Submission.Flag7Groups
import Submission.Flag7Checks.G006V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 8, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G008V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 8) 0 = 2634650776792211420675244951594050165912969677540730710874469921110354585760 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 8) = (1 : ℚ) / 50 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 8).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G008V0
