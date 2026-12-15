import Submission.Flag7Groups
import Submission.Flag7Checks.G044V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 45, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G045V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 45) 0 = 117329398005008770047917201056809538617880911837133089508516991358000694144 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 45) = (3 : ℚ) / 56 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 45).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G045V0
