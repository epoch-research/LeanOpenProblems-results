import Submission.Flag7LocalCore
import Submission.Flag7Checks.G080V0
import Submission.Flag7Checks.G080V2
import Submission.Flag7Checks.G080V4
import Submission.Flag7Checks.G080V5
import Submission.Flag7Checks.G081V0
import Submission.Flag7Checks.G081V1
import Submission.Flag7Checks.G081V2
import Submission.Flag7Checks.G081V4
import Submission.Flag7Checks.G081V5
import Submission.Flag7Checks.G081V6
import Submission.Flag7Checks.G082V0
import Submission.Flag7Checks.G082V1
import Submission.Flag7Checks.G082V2
import Submission.Flag7Checks.G082V4
import Submission.Flag7Checks.G082V5
import Submission.Flag7Checks.G082V6
import Submission.Flag7Checks.G083V0
import Submission.Flag7Checks.G083V2
import Submission.Flag7Checks.G083V4
import Submission.Flag7Checks.G083V5
import Submission.Flag7Checks.G084V0
import Submission.Flag7Checks.G084V4
import Submission.Flag7Checks.G084V6
import Submission.Flag7Checks.G085V0
import Submission.Flag7Checks.G085V3
import Submission.Flag7Checks.G086V0
import Submission.Flag7Checks.G086V3
import Submission.Flag7Checks.G086V4
import Submission.Flag7Checks.G086V6
import Submission.Flag7Checks.G087V0
import Submission.Flag7Checks.G087V2
import Submission.Flag7Checks.G087V4
import Submission.Flag7Checks.G087V6
import Submission.Flag7Checks.G088V0
import Submission.Flag7Checks.G088V3
import Submission.Flag7Checks.G088V4
import Submission.Flag7Checks.G088V5
import Submission.Flag7Checks.G089V0
import Submission.Flag7Checks.G089V4

set_option Elab.async false

/-! # Exact residuals for representatives 80 through 89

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

/-- Exact residual coefficient on catalog representative 80. -/
theorem residual_080 :
    target ℚ (Flag7Catalog.representative 80) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 80)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 80) G080V0.triangle_free,
    G080V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a080_0_1_orbit, a080_2_3_orbit, a080_5_6_orbit, G080V0.group_exact,
    G080V2.group_exact, G080V4.group_exact, G080V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_080 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 80)) ≤
      target ℚ (Flag7Catalog.representative 80) := by
  have h := residual_080
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 81. -/
theorem residual_081 :
    target ℚ (Flag7Catalog.representative 81) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 81)) = (1043817376282694038444830047001646117901999926667802930141217153890743 : ℚ) / 2854899076695411297539090786851955676859563737562227527452048000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 81) G081V0.triangle_free,
    G081V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a081_2_3_orbit, G081V0.group_exact, G081V1.group_exact, G081V2.group_exact,
    G081V4.group_exact, G081V5.group_exact, G081V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_081 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 81)) ≤
      target ℚ (Flag7Catalog.representative 81) := by
  have h := residual_081
  have hpos : (0 : ℚ) ≤ (1043817376282694038444830047001646117901999926667802930141217153890743 : ℚ) / 2854899076695411297539090786851955676859563737562227527452048000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 82. -/
theorem residual_082 :
    target ℚ (Flag7Catalog.representative 82) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 82)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 82) G082V0.triangle_free,
    G082V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a082_2_3_orbit, G082V0.group_exact, G082V1.group_exact, G082V2.group_exact,
    G082V4.group_exact, G082V5.group_exact, G082V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_082 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 82)) ≤
      target ℚ (Flag7Catalog.representative 82) := by
  have h := residual_082
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 83. -/
theorem residual_083 :
    target ℚ (Flag7Catalog.representative 83) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 83)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 83) G083V0.triangle_free,
    G083V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a083_0_1_orbit, a083_2_3_orbit, a083_5_6_orbit, G083V0.group_exact,
    G083V2.group_exact, G083V4.group_exact, G083V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_083 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 83)) ≤
      target ℚ (Flag7Catalog.representative 83) := by
  have h := residual_083
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 84. -/
theorem residual_084 :
    target ℚ (Flag7Catalog.representative 84) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 84)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 84) G084V0.triangle_free,
    G084V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a084_0_1_orbit, a084_0_2_orbit, a084_0_3_orbit, a084_4_5_orbit,
    G084V0.group_exact, G084V4.group_exact, G084V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_084 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 84)) ≤
      target ℚ (Flag7Catalog.representative 84) := by
  have h := residual_084
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 85. -/
theorem residual_085 :
    target ℚ (Flag7Catalog.representative 85) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 85)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 85) G085V0.triangle_free,
    G085V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a085_0_1_orbit, a085_0_2_orbit, a085_0_4_orbit, a085_0_5_orbit,
    a085_0_6_orbit, G085V0.group_exact, G085V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_085 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 85)) ≤
      target ℚ (Flag7Catalog.representative 85) := by
  have h := residual_085
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 86. -/
theorem residual_086 :
    target ℚ (Flag7Catalog.representative 86) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 86)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 86) G086V0.triangle_free,
    G086V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a086_0_1_orbit, a086_0_2_orbit, a086_4_5_orbit, G086V0.group_exact,
    G086V3.group_exact, G086V4.group_exact, G086V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_086 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 86)) ≤
      target ℚ (Flag7Catalog.representative 86) := by
  have h := residual_086
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 87. -/
theorem residual_087 :
    target ℚ (Flag7Catalog.representative 87) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 87)) = (4175420899068121999186049029588632685856915895729762234707136315063719 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 87) G087V0.triangle_free,
    G087V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a087_0_1_orbit, a087_2_3_orbit, a087_4_5_orbit, G087V0.group_exact,
    G087V2.group_exact, G087V4.group_exact, G087V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_087 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 87)) ≤
      target ℚ (Flag7Catalog.representative 87) := by
  have h := residual_087
  have hpos : (0 : ℚ) ≤ (4175420899068121999186049029588632685856915895729762234707136315063719 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 88. -/
theorem residual_088 :
    target ℚ (Flag7Catalog.representative 88) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 88)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 88) G088V0.triangle_free,
    G088V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a088_0_1_orbit, a088_0_2_orbit, a088_5_6_orbit, G088V0.group_exact,
    G088V3.group_exact, G088V4.group_exact, G088V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_088 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 88)) ≤
      target ℚ (Flag7Catalog.representative 88) := by
  have h := residual_088
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 89. -/
theorem residual_089 :
    target ℚ (Flag7Catalog.representative 89) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 89)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 89) G089V0.triangle_free,
    G089V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a089_0_1_orbit, a089_0_2_orbit, a089_0_3_orbit, a089_4_5_orbit,
    a089_4_6_orbit, G089V0.group_exact, G089V4.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_089 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 89)) ≤
      target ℚ (Flag7Catalog.representative 89) := by
  have h := residual_089
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
