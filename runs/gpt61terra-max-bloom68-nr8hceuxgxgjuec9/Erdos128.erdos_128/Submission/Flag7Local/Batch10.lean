import Submission.Flag7LocalCore
import Submission.Flag7Checks.G100V0
import Submission.Flag7Checks.G100V2
import Submission.Flag7Checks.G100V3
import Submission.Flag7Checks.G100V4
import Submission.Flag7Checks.G100V6
import Submission.Flag7Checks.G101V0
import Submission.Flag7Checks.G101V1
import Submission.Flag7Checks.G101V2
import Submission.Flag7Checks.G101V3
import Submission.Flag7Checks.G102V0
import Submission.Flag7Checks.G102V1
import Submission.Flag7Checks.G102V3
import Submission.Flag7Checks.G102V4
import Submission.Flag7Checks.G102V6
import Submission.Flag7Checks.G103V0
import Submission.Flag7Checks.G103V1
import Submission.Flag7Checks.G103V3
import Submission.Flag7Checks.G103V4
import Submission.Flag7Checks.G103V5
import Submission.Flag7Checks.G104V0
import Submission.Flag7Checks.G104V1
import Submission.Flag7Checks.G104V4
import Submission.Flag7Checks.G104V5
import Submission.Flag7Checks.G105V0
import Submission.Flag7Checks.G105V1
import Submission.Flag7Checks.G105V3
import Submission.Flag7Checks.G106V0
import Submission.Flag7Checks.G106V3
import Submission.Flag7Checks.G106V6

set_option Elab.async false

/-! # Exact residuals for representatives 100 through 106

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

/-- Exact residual coefficient on catalog representative 100. -/
theorem residual_100 :
    target ℚ (Flag7Catalog.representative 100) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 100)) = (4175733284563325864602181866201005585861448188357497806586400307051559 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 100) G100V0.triangle_free,
    G100V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a100_0_1_orbit, a100_3_5_orbit, G100V0.group_exact, G100V2.group_exact,
    G100V3.group_exact, G100V4.group_exact, G100V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_100 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 100)) ≤
      target ℚ (Flag7Catalog.representative 100) := by
  have h := residual_100
  have hpos : (0 : ℚ) ≤ (4175733284563325864602181866201005585861448188357497806586400307051559 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 101. -/
theorem residual_101 :
    target ℚ (Flag7Catalog.representative 101) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 101)) = (2783483986765792819353867935135643555826592595025785133834945632997333 : ℚ) / 7613064204521096793437575431605215138292169966832606739872128000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 101) G101V0.triangle_free,
    G101V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a101_0_5_orbit, a101_1_6_orbit, a101_2_4_orbit, G101V0.group_exact,
    G101V1.group_exact, G101V2.group_exact, G101V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_101 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 101)) ≤
      target ℚ (Flag7Catalog.representative 101) := by
  have h := residual_101
  have hpos : (0 : ℚ) ≤ (2783483986765792819353867935135643555826592595025785133834945632997333 : ℚ) / 7613064204521096793437575431605215138292169966832606739872128000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 102. -/
theorem residual_102 :
    target ℚ (Flag7Catalog.representative 102) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 102)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 102) G102V0.triangle_free,
    G102V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a102_1_2_orbit, a102_4_5_orbit, G102V0.group_exact, G102V1.group_exact,
    G102V3.group_exact, G102V4.group_exact, G102V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_102 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 102)) ≤
      target ℚ (Flag7Catalog.representative 102) := by
  have h := residual_102
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 103. -/
theorem residual_103 :
    target ℚ (Flag7Catalog.representative 103) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 103)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 103) G103V0.triangle_free,
    G103V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a103_1_2_orbit, a103_5_6_orbit, G103V0.group_exact, G103V1.group_exact,
    G103V3.group_exact, G103V4.group_exact, G103V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_103 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 103)) ≤
      target ℚ (Flag7Catalog.representative 103) := by
  have h := residual_103
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 104. -/
theorem residual_104 :
    target ℚ (Flag7Catalog.representative 104) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 104)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 104) G104V0.triangle_free,
    G104V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a104_0_3_orbit, a104_1_2_orbit, a104_5_6_orbit, G104V0.group_exact,
    G104V1.group_exact, G104V4.group_exact, G104V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_104 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 104)) ≤
      target ℚ (Flag7Catalog.representative 104) := by
  have h := residual_104
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 105. -/
theorem residual_105 :
    target ℚ (Flag7Catalog.representative 105) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 105)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 105) G105V0.triangle_free,
    G105V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a105_0_5_orbit, a105_1_2_orbit, a105_1_4_orbit, a105_1_6_orbit,
    G105V0.group_exact, G105V1.group_exact, G105V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_105 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 105)) ≤
      target ℚ (Flag7Catalog.representative 105) := by
  have h := residual_105
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 106. -/
theorem residual_106 :
    target ℚ (Flag7Catalog.representative 106) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 106)) = (99441864550339701064213945760751012924849171233480605984366970582341 : ℚ) / 271895150161467742622770551128757683510434641672593097852576000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 106) G106V0.triangle_free,
    G106V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a106_0_1_orbit, a106_0_2_orbit, a106_3_4_orbit, a106_3_5_orbit,
    G106V0.group_exact, G106V3.group_exact, G106V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_106 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 106)) ≤
      target ℚ (Flag7Catalog.representative 106) := by
  have h := residual_106
  have hpos : (0 : ℚ) ≤ (99441864550339701064213945760751012924849171233480605984366970582341 : ℚ) / 271895150161467742622770551128757683510434641672593097852576000000000000 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
