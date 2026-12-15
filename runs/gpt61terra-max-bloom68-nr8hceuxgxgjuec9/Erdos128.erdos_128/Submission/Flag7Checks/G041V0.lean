import Submission.Flag7Groups
import Submission.Flag7Checks.G040V2

set_option Elab.async false

/-! Exact finite arithmetic checks for representative 41, first-position orbit 0. -/
namespace FiniteFlagAlgebra.Flag7Checks.G041V0
open FiniteFlagAlgebra.Flag7Groups FiniteFlagAlgebra.Flag7SubsetTarget
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Integer SOS numerator for this first-position group. -/
theorem group_exact : groupNumerator (Flag7Catalog.representative 41) 0 = -1962588698192929103208107716102842883050460291692102832103380506478567632672 := by
  decide +kernel

/-- Exact subset target, computed using the graph-theoretic tests. -/
theorem target_exact : subsetTarget (Flag7Catalog.representative 41) = (-3 : ℚ) / 175 := by
  decide +kernel

/-- This candidate is triangle-free; its simplicity holds for every code. -/
theorem triangle_free : (Flag7Catalog.representative 41).TriangleFree := by
  decide +kernel

end FiniteFlagAlgebra.Flag7Checks.G041V0
