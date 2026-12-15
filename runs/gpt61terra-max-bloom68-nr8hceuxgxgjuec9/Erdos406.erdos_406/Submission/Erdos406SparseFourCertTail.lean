import Submission.Erdos406SparseFourDefs

/-! Kernel-reduced stable and shifted sparse-exponent certificates. -/
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
namespace Erdos406SparseFourCertificates
open Erdos406SparseFourDefs

theorem lowShiftFour_2 : lowShiftFour 2 = true := by decide
theorem lowShiftFour_3 : lowShiftFour 3 = true := by decide
theorem lowShiftFour_4 : lowShiftFour 4 = true := by decide
theorem lowShiftFour_5 : lowShiftFour 5 = true := by decide
theorem lowShiftFour_6 : lowShiftFour 6 = true := by decide
theorem lowShiftFour_7 : lowShiftFour 7 = true := by decide
theorem lowShiftFour_8 : lowShiftFour 8 = true := by decide
theorem lowShiftFour_9 : lowShiftFour 9 = true := by decide

theorem lowOffsetFour_2 : lowOffsetFour 2 = true := by decide
theorem lowOffsetFour_3 : lowOffsetFour 3 = true := by decide
theorem lowOffsetFour_4 : lowOffsetFour 4 = true := by decide
theorem lowOffsetFour_5 : lowOffsetFour 5 = true := by decide
theorem lowOffsetFour_6 : lowOffsetFour 6 = true := by decide

theorem highFour_checked : highFour = true := by decide
theorem highShiftFour_checked : highShiftFour = true := by decide
theorem highOffsetFour_checked : highOffsetFour = true := by decide

theorem normalized_modulus_11 :
    GKPCarry.powMod 4 (3^10) (3^22) / 3^11 = 101266 := by decide

theorem normalized_modulus_24 :
    GKPCarry.powMod 4 (3^23) (3^48) / 3^24 = 73457824903 := by decide

#print axioms highFour_checked
#print axioms highShiftFour_checked
#print axioms highOffsetFour_checked
#print axioms normalized_modulus_24
end Erdos406SparseFourCertificates
