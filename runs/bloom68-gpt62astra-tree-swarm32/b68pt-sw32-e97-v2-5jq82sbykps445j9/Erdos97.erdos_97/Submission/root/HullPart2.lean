import Submission.HullCheck

/-! # Verified block of adjacent turns -/
namespace Torus97
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block16 : sectionCheck 16 = true := by decide +kernel
theorem block17 : sectionCheck 17 = true := by decide +kernel
theorem block18 : sectionCheck 18 = true := by decide +kernel
theorem block19 : sectionCheck 19 = true := by decide +kernel
theorem block20 : sectionCheck 20 = true := by decide +kernel
theorem block21 : sectionCheck 21 = true := by decide +kernel
theorem block22 : sectionCheck 22 = true := by decide +kernel
theorem block23 : sectionCheck 23 = true := by decide +kernel
end Torus97
