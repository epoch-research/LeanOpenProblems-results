import Submission.Flag7Groups
import Submission.Flag7Checks.G033V4

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 34, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G034V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 34) 0 = 3215584427420726091438403738766018572141850625040233088144884048291629114880 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 34) = (4 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 34).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G034V0
