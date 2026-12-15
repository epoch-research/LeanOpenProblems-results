import Submission.Flag7LocalCore
import Submission.Flag7Checks.G030V0
import Submission.Flag7Checks.G030V3
import Submission.Flag7Checks.G030V5
import Submission.Flag7Checks.G030V6
import Submission.Flag7Checks.G031V0
import Submission.Flag7Checks.G031V4
import Submission.Flag7Checks.G031V5
import Submission.Flag7Checks.G032V0
import Submission.Flag7Checks.G032V3
import Submission.Flag7Checks.G032V5
import Submission.Flag7Checks.G033V0
import Submission.Flag7Checks.G033V4
import Submission.Flag7Checks.G033V5
import Submission.Flag7Checks.G033V6
import Submission.Flag7Checks.G034V0
import Submission.Flag7Checks.G034V5
import Submission.Flag7Checks.G035V0
import Submission.Flag7Checks.G035V2
import Submission.Flag7Checks.G035V4
import Submission.Flag7Checks.G035V6
import Submission.Flag7Checks.G036V0
import Submission.Flag7Checks.G036V3
import Submission.Flag7Checks.G037V0
import Submission.Flag7Checks.G037V1
import Submission.Flag7Checks.G037V2
import Submission.Flag7Checks.G037V3
import Submission.Flag7Checks.G038V0
import Submission.Flag7Checks.G038V2
import Submission.Flag7Checks.G038V3
import Submission.Flag7Checks.G038V4
import Submission.Flag7Checks.G038V6
import Submission.Flag7Checks.G039V0
import Submission.Flag7Checks.G039V2
import Submission.Flag7Checks.G039V6

set_option Elab.async false

/-! # Exact residuals for representatives 30 through 39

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

/-- Exact residual coefficient on catalog representative 30. -/
theorem residual_030 :
    target ℚ (Flag7Catalog.representative 30) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 30)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 30) G030V0.triangle_free,
    G030V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a030_0_1_orbit, a030_0_2_orbit, a030_3_4_orbit, G030V0.group_exact,
    G030V3.group_exact, G030V5.group_exact, G030V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_030 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 30)) ≤
      target ℚ (Flag7Catalog.representative 30) := by
  have h := residual_030
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 31. -/
theorem residual_031 :
    target ℚ (Flag7Catalog.representative 31) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 31)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 31) G031V0.triangle_free,
    G031V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a031_0_1_orbit, a031_0_2_orbit, a031_0_3_orbit, a031_5_6_orbit,
    G031V0.group_exact, G031V4.group_exact, G031V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_031 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 31)) ≤
      target ℚ (Flag7Catalog.representative 31) := by
  have h := residual_031
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 32. -/
theorem residual_032 :
    target ℚ (Flag7Catalog.representative 32) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 32)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 32) G032V0.triangle_free,
    G032V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a032_0_1_orbit, a032_0_2_orbit, a032_3_4_orbit, a032_5_6_orbit,
    G032V0.group_exact, G032V3.group_exact, G032V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_032 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 32)) ≤
      target ℚ (Flag7Catalog.representative 32) := by
  have h := residual_032
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 33. -/
theorem residual_033 :
    target ℚ (Flag7Catalog.representative 33) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 33)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 33) G033V0.triangle_free,
    G033V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a033_0_1_orbit, a033_0_2_orbit, a033_0_3_orbit, G033V0.group_exact,
    G033V4.group_exact, G033V5.group_exact, G033V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_033 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 33)) ≤
      target ℚ (Flag7Catalog.representative 33) := by
  have h := residual_033
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 34. -/
theorem residual_034 :
    target ℚ (Flag7Catalog.representative 34) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 34)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 34) G034V0.triangle_free,
    G034V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a034_0_1_orbit, a034_0_2_orbit, a034_0_3_orbit, a034_0_4_orbit,
    a034_5_6_orbit, G034V0.group_exact, G034V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_034 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 34)) ≤
      target ℚ (Flag7Catalog.representative 34) := by
  have h := residual_034
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 35. -/
theorem residual_035 :
    target ℚ (Flag7Catalog.representative 35) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 35)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 35) G035V0.triangle_free,
    G035V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a035_0_1_orbit, a035_2_3_orbit, a035_4_5_orbit, G035V0.group_exact,
    G035V2.group_exact, G035V4.group_exact, G035V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_035 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 35)) ≤
      target ℚ (Flag7Catalog.representative 35) := by
  have h := residual_035
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 36. -/
theorem residual_036 :
    target ℚ (Flag7Catalog.representative 36) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 36)) = (14447065809390296044955300652187210340737876874352939917060468341893231 : ℚ) / 158605504260856183196616154825108648714420207642345973747336000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 36) G036V0.triangle_free,
    G036V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a036_0_1_orbit, a036_0_2_orbit, a036_0_4_orbit, a036_0_5_orbit,
    a036_0_6_orbit, G036V0.group_exact, G036V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_036 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 36)) ≤
      target ℚ (Flag7Catalog.representative 36) := by
  have h := residual_036
  have hpos : (0 : ℚ) ≤ (14447065809390296044955300652187210340737876874352939917060468341893231 : ℚ) / 158605504260856183196616154825108648714420207642345973747336000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 37. -/
theorem residual_037 :
    target ℚ (Flag7Catalog.representative 37) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 37)) = (116075802083186520522509006063146253927187858629278424017731412752111 : ℚ) / 317211008521712366393232309650217297428840415284691947494672000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 37) G037V0.triangle_free,
    G037V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a037_0_6_orbit, a037_1_5_orbit, a037_2_4_orbit, G037V0.group_exact,
    G037V1.group_exact, G037V2.group_exact, G037V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_037 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 37)) ≤
      target ℚ (Flag7Catalog.representative 37) := by
  have h := residual_037
  have hpos : (0 : ℚ) ≤ (116075802083186520522509006063146253927187858629278424017731412752111 : ℚ) / 317211008521712366393232309650217297428840415284691947494672000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 38. -/
theorem residual_038 :
    target ℚ (Flag7Catalog.representative 38) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 38)) = (4176313191774322214885541702679176125533749112302157514661142639656671 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 38) G038V0.triangle_free,
    G038V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a038_0_1_orbit, a038_4_5_orbit, G038V0.group_exact, G038V2.group_exact,
    G038V3.group_exact, G038V4.group_exact, G038V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_038 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 38)) ≤
      target ℚ (Flag7Catalog.representative 38) := by
  have h := residual_038
  have hpos : (0 : ℚ) ≤ (4176313191774322214885541702679176125533749112302157514661142639656671 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 39. -/
theorem residual_039 :
    target ℚ (Flag7Catalog.representative 39) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 39)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 39) G039V0.triangle_free,
    G039V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a039_0_1_orbit, a039_0_4_orbit, a039_0_5_orbit, a039_2_3_orbit,
    G039V0.group_exact, G039V2.group_exact, G039V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_039 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 39)) ≤
      target ℚ (Flag7Catalog.representative 39) := by
  have h := residual_039
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
