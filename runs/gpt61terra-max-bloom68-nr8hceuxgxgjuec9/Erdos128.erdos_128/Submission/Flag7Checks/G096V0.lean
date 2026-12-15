import Submission.Flag7Groups
import Submission.Flag7Checks.G095V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 96, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G096V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 96) 0 = -8794225391402157328320135784519673421673974268911253993037364703820512627200 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 96) = (-19 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 96).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G096V0
