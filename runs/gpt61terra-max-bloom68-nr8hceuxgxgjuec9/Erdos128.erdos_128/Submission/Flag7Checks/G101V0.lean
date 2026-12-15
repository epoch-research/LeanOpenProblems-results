import Submission.Flag7Groups
import Submission.Flag7Checks.G100V3

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 101, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G101V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 101) 0 = 548613193211308891166803738429965198691237453151696546037682125497157619392 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 101) = (-67 : ℚ) / 2800 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 101).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G101V0
