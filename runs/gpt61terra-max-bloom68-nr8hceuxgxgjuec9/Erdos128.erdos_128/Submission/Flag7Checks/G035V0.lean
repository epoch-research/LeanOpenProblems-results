import Submission.Flag7Groups
import Submission.Flag7Checks.G033V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 35, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G035V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 35) 0 = 965068098700019812194232045887267433752359403759286593598920709787752479680 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 35) = (3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 35).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G035V0
