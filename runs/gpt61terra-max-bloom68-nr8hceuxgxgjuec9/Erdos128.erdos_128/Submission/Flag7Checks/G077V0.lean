import Submission.Flag7Groups
import Submission.Flag7Checks.G076V0

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 77, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G077V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 77) 0 = 467000529712098840288845796945541746964111030349142240653434711353718664640 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 77) = (3 : ℚ) / 350 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 77).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G077V0
