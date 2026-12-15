import Submission.Flag7LocalCore
import Submission.Flag7Checks.G050V0
import Submission.Flag7Checks.G050V1
import Submission.Flag7Checks.G050V3
import Submission.Flag7Checks.G050V4
import Submission.Flag7Checks.G050V5
import Submission.Flag7Checks.G050V6
import Submission.Flag7Checks.G051V0
import Submission.Flag7Checks.G051V1
import Submission.Flag7Checks.G051V3
import Submission.Flag7Checks.G051V5
import Submission.Flag7Checks.G052V0
import Submission.Flag7Checks.G052V1
import Submission.Flag7Checks.G052V2
import Submission.Flag7Checks.G052V3
import Submission.Flag7Checks.G052V4
import Submission.Flag7Checks.G052V5
import Submission.Flag7Checks.G052V6
import Submission.Flag7Checks.G053V0
import Submission.Flag7Checks.G053V1
import Submission.Flag7Checks.G053V3
import Submission.Flag7Checks.G053V5
import Submission.Flag7Checks.G053V6
import Submission.Flag7Checks.G054V0
import Submission.Flag7Checks.G054V1
import Submission.Flag7Checks.G054V3
import Submission.Flag7Checks.G054V4
import Submission.Flag7Checks.G054V5
import Submission.Flag7Checks.G054V6
import Submission.Flag7Checks.G055V0
import Submission.Flag7Checks.G055V1
import Submission.Flag7Checks.G055V3
import Submission.Flag7Checks.G055V4
import Submission.Flag7Checks.G055V5
import Submission.Flag7Checks.G055V6
import Submission.Flag7Checks.G056V0
import Submission.Flag7Checks.G056V1
import Submission.Flag7Checks.G056V3
import Submission.Flag7Checks.G056V4
import Submission.Flag7Checks.G056V5
import Submission.Flag7Checks.G056V6
import Submission.Flag7Checks.G057V0
import Submission.Flag7Checks.G057V1
import Submission.Flag7Checks.G057V3
import Submission.Flag7Checks.G057V5
import Submission.Flag7Checks.G058V0
import Submission.Flag7Checks.G058V1
import Submission.Flag7Checks.G058V2
import Submission.Flag7Checks.G058V5
import Submission.Flag7Checks.G059V0
import Submission.Flag7Checks.G059V1
import Submission.Flag7Checks.G059V3
import Submission.Flag7Checks.G059V4
import Submission.Flag7Checks.G059V5
import Submission.Flag7Checks.G059V6

set_option Elab.async false

/-! # Exact residuals for representatives 50 through 59

Each target is an exact subset enumeration. Each integer group is checked
independently; first-position orbit equalities are proved from automorphisms.
-/
namespace FiniteFlagAlgebra.Flag7Local
open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Groups
open FiniteFlagAlgebra.Flag7LocalCore FiniteFlagAlgebra.Flag7Dispatch
open FiniteFlagAlgebra.Flag7EffectiveBlocks FiniteFlagAlgebra.Flag7SubsetTarget
open FiniteFlagAlgebra.Flag7GroupSymmetry FiniteFlagAlgebra.Flag7Checks
open FiniteFlagAlgebra.Flag7Autos
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact residual coefficient on catalog representative 50. -/
theorem residual_050 :
    target ℚ (Flag7Catalog.representative 50) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 50)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 50) G050V0.triangle_free,
    G050V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a050_1_2_orbit, G050V0.group_exact, G050V1.group_exact, G050V3.group_exact,
    G050V4.group_exact, G050V5.group_exact, G050V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_050 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 50)) ≤
      target ℚ (Flag7Catalog.representative 50) := by
  have h := residual_050
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 51. -/
theorem residual_051 :
    target ℚ (Flag7Catalog.representative 51) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 51)) = (261270420072641115292498735791017173977597819804357778972174239856619 : ℚ) / 713724769173852824384772696712988919214890934390556881863012000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 51) G051V0.triangle_free,
    G051V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a051_0_6_orbit, a051_1_2_orbit, a051_3_4_orbit, G051V0.group_exact,
    G051V1.group_exact, G051V3.group_exact, G051V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_051 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 51)) ≤
      target ℚ (Flag7Catalog.representative 51) := by
  have h := residual_051
  have hpos : (0 : ℚ) ≤ (261270420072641115292498735791017173977597819804357778972174239856619 : ℚ) / 713724769173852824384772696712988919214890934390556881863012000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 52. -/
theorem residual_052 :
    target ℚ (Flag7Catalog.representative 52) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 52)) = (1746332798017104018415055552997811134152399503342756275417112394133213571 : ℚ) / 45678385227126580760625452589631290829753019800995640439232768000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 52) G052V0.triangle_free,
    G052V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [G052V0.group_exact, G052V1.group_exact, G052V2.group_exact, G052V3.group_exact,
    G052V4.group_exact, G052V5.group_exact, G052V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_052 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 52)) ≤
      target ℚ (Flag7Catalog.representative 52) := by
  have h := residual_052
  have hpos : (0 : ℚ) ≤ (1746332798017104018415055552997811134152399503342756275417112394133213571 : ℚ) / 45678385227126580760625452589631290829753019800995640439232768000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 53. -/
theorem residual_053 :
    target ℚ (Flag7Catalog.representative 53) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 53)) = (1394868802466752628850256608325915643584226023935617098465220672815769 : ℚ) / 3806532102260548396718787715802607569146084983416303369936064000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 53) G053V0.triangle_free,
    G053V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a053_0_4_orbit, a053_1_2_orbit, G053V0.group_exact, G053V1.group_exact,
    G053V3.group_exact, G053V5.group_exact, G053V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_053 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 53)) ≤
      target ℚ (Flag7Catalog.representative 53) := by
  have h := residual_053
  have hpos : (0 : ℚ) ≤ (1394868802466752628850256608325915643584226023935617098465220672815769 : ℚ) / 3806532102260548396718787715802607569146084983416303369936064000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 54. -/
theorem residual_054 :
    target ℚ (Flag7Catalog.representative 54) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 54)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 54) G054V0.triangle_free,
    G054V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a054_1_2_orbit, G054V0.group_exact, G054V1.group_exact, G054V3.group_exact,
    G054V4.group_exact, G054V5.group_exact, G054V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_054 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 54)) ≤
      target ℚ (Flag7Catalog.representative 54) := by
  have h := residual_054
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 55. -/
theorem residual_055 :
    target ℚ (Flag7Catalog.representative 55) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 55)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 55) G055V0.triangle_free,
    G055V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a055_1_2_orbit, G055V0.group_exact, G055V1.group_exact, G055V3.group_exact,
    G055V4.group_exact, G055V5.group_exact, G055V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_055 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 55)) ≤
      target ℚ (Flag7Catalog.representative 55) := by
  have h := residual_055
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 56. -/
theorem residual_056 :
    target ℚ (Flag7Catalog.representative 56) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 56)) = (4175615701662567063484304047383957305964590484719286970960252626246859 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 56) G056V0.triangle_free,
    G056V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a056_1_2_orbit, G056V0.group_exact, G056V1.group_exact, G056V3.group_exact,
    G056V4.group_exact, G056V5.group_exact, G056V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_056 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 56)) ≤
      target ℚ (Flag7Catalog.representative 56) := by
  have h := residual_056
  have hpos : (0 : ℚ) ≤ (4175615701662567063484304047383957305964590484719286970960252626246859 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 57. -/
theorem residual_057 :
    target ℚ (Flag7Catalog.representative 57) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 57)) = (115967094136727780308640907386522410575517586209101341987987285860699 : ℚ) / 317211008521712366393232309650217297428840415284691947494672000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 57) G057V0.triangle_free,
    G057V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a057_0_4_orbit, a057_1_2_orbit, a057_5_6_orbit, G057V0.group_exact,
    G057V1.group_exact, G057V3.group_exact, G057V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_057 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 57)) ≤
      target ℚ (Flag7Catalog.representative 57) := by
  have h := residual_057
  have hpos : (0 : ℚ) ≤ (115967094136727780308640907386522410575517586209101341987987285860699 : ℚ) / 317211008521712366393232309650217297428840415284691947494672000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 58. -/
theorem residual_058 :
    target ℚ (Flag7Catalog.representative 58) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 58)) = (145028646396371462667269013701073082545128072264328228496683383483017121 : ℚ) / 570979815339082259507818157370391135371912747512445505490409600000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 58) G058V0.triangle_free,
    G058V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a058_0_4_orbit, a058_2_3_orbit, a058_5_6_orbit, G058V0.group_exact,
    G058V1.group_exact, G058V2.group_exact, G058V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_058 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 58)) ≤
      target ℚ (Flag7Catalog.representative 58) := by
  have h := residual_058
  have hpos : (0 : ℚ) ≤ (145028646396371462667269013701073082545128072264328228496683383483017121 : ℚ) / 570979815339082259507818157370391135371912747512445505490409600000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 59. -/
theorem residual_059 :
    target ℚ (Flag7Catalog.representative 59) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 59)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 59) G059V0.triangle_free,
    G059V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a059_1_2_orbit, G059V0.group_exact, G059V1.group_exact, G059V3.group_exact,
    G059V4.group_exact, G059V5.group_exact, G059V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_059 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 59)) ≤
      target ℚ (Flag7Catalog.representative 59) := by
  have h := residual_059
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
