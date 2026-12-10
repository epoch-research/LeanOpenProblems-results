import Submission.HullCheck

/-! # Verified block of adjacent turns -/
namespace Torus97
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem block00 : sectionCheck 0 = true := by decide +kernel
theorem block01 : sectionCheck 1 = true := by decide +kernel
theorem block02 : sectionCheck 2 = true := by decide +kernel
theorem block03 : sectionCheck 3 = true := by decide +kernel
theorem block04 : sectionCheck 4 = true := by decide +kernel
theorem block05 : sectionCheck 5 = true := by decide +kernel
theorem block06 : sectionCheck 6 = true := by decide +kernel
theorem block07 : sectionCheck 7 = true := by decide +kernel
end Torus97
