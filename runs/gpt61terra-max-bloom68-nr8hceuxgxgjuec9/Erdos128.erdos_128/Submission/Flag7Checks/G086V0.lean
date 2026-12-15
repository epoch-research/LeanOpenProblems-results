import Submission.Flag7Groups
import Submission.Flag7Checks.G084V6

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 86, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G086V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 86) 0 = 5743335081337481778480855634874314881099601074770152877667795227012502005760 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 86) = (1 : ℚ) / 35 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 86).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G086V0
