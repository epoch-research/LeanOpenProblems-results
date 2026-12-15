import Submission.Flag7LocalCore
import Submission.Flag7Checks.G000V0
import Submission.Flag7Checks.G001V0
import Submission.Flag7Checks.G001V1
import Submission.Flag7Checks.G002V0
import Submission.Flag7Checks.G002V2
import Submission.Flag7Checks.G002V6
import Submission.Flag7Checks.G003V0
import Submission.Flag7Checks.G003V3
import Submission.Flag7Checks.G003V6
import Submission.Flag7Checks.G004V0
import Submission.Flag7Checks.G004V4
import Submission.Flag7Checks.G004V6
import Submission.Flag7Checks.G005V0
import Submission.Flag7Checks.G005V5
import Submission.Flag7Checks.G005V6
import Submission.Flag7Checks.G006V0
import Submission.Flag7Checks.G006V6
import Submission.Flag7Checks.G007V0
import Submission.Flag7Checks.G007V2
import Submission.Flag7Checks.G008V0
import Submission.Flag7Checks.G008V1
import Submission.Flag7Checks.G008V2
import Submission.Flag7Checks.G009V0
import Submission.Flag7Checks.G009V1
import Submission.Flag7Checks.G009V3
import Submission.Flag7Checks.G009V6

set_option Elab.async false

/-! # Exact residuals for representatives 0 through 9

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

/-- Exact residual coefficient on catalog representative 0. -/
theorem residual_000 :
    target ℚ (Flag7Catalog.representative 0) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 0)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 0) G000V0.triangle_free,
    G000V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a000_0_1_orbit, a000_0_2_orbit, a000_0_3_orbit, a000_0_4_orbit,
    a000_0_5_orbit, a000_0_6_orbit, G000V0.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_000 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 0)) ≤
      target ℚ (Flag7Catalog.representative 0) := by
  have h := residual_000
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 1. -/
theorem residual_001 :
    target ℚ (Flag7Catalog.representative 1) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 1)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 1) G001V0.triangle_free,
    G001V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a001_0_6_orbit, a001_1_2_orbit, a001_1_3_orbit, a001_1_4_orbit,
    a001_1_5_orbit, G001V0.group_exact, G001V1.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_001 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 1)) ≤
      target ℚ (Flag7Catalog.representative 1) := by
  have h := residual_001
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 2. -/
theorem residual_002 :
    target ℚ (Flag7Catalog.representative 2) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 2)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 2) G002V0.triangle_free,
    G002V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a002_0_1_orbit, a002_2_3_orbit, a002_2_4_orbit, a002_2_5_orbit,
    G002V0.group_exact, G002V2.group_exact, G002V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_002 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 2)) ≤
      target ℚ (Flag7Catalog.representative 2) := by
  have h := residual_002
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 3. -/
theorem residual_003 :
    target ℚ (Flag7Catalog.representative 3) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 3)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 3) G003V0.triangle_free,
    G003V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a003_0_1_orbit, a003_0_2_orbit, a003_3_4_orbit, a003_3_5_orbit,
    G003V0.group_exact, G003V3.group_exact, G003V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_003 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 3)) ≤
      target ℚ (Flag7Catalog.representative 3) := by
  have h := residual_003
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 4. -/
theorem residual_004 :
    target ℚ (Flag7Catalog.representative 4) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 4)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 4) G004V0.triangle_free,
    G004V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a004_0_1_orbit, a004_0_2_orbit, a004_0_3_orbit, a004_4_5_orbit,
    G004V0.group_exact, G004V4.group_exact, G004V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_004 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 4)) ≤
      target ℚ (Flag7Catalog.representative 4) := by
  have h := residual_004
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 5. -/
theorem residual_005 :
    target ℚ (Flag7Catalog.representative 5) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 5)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 5) G005V0.triangle_free,
    G005V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a005_0_1_orbit, a005_0_2_orbit, a005_0_3_orbit, a005_0_4_orbit,
    G005V0.group_exact, G005V5.group_exact, G005V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_005 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 5)) ≤
      target ℚ (Flag7Catalog.representative 5) := by
  have h := residual_005
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 6. -/
theorem residual_006 :
    target ℚ (Flag7Catalog.representative 6) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 6)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 6) G006V0.triangle_free,
    G006V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a006_0_1_orbit, a006_0_2_orbit, a006_0_3_orbit, a006_0_4_orbit,
    a006_0_5_orbit, G006V0.group_exact, G006V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_006 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 6)) ≤
      target ℚ (Flag7Catalog.representative 6) := by
  have h := residual_006
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 7. -/
theorem residual_007 :
    target ℚ (Flag7Catalog.representative 7) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 7)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 7) G007V0.triangle_free,
    G007V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a007_0_1_orbit, a007_0_5_orbit, a007_0_6_orbit, a007_2_3_orbit,
    a007_2_4_orbit, G007V0.group_exact, G007V2.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_007 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 7)) ≤
      target ℚ (Flag7Catalog.representative 7) := by
  have h := residual_007
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 8. -/
theorem residual_008 :
    target ℚ (Flag7Catalog.representative 8) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 8)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 8) G008V0.triangle_free,
    G008V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a008_0_6_orbit, a008_1_5_orbit, a008_2_3_orbit, a008_2_4_orbit,
    G008V0.group_exact, G008V1.group_exact, G008V2.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_008 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 8)) ≤
      target ℚ (Flag7Catalog.representative 8) := by
  have h := residual_008
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 9. -/
theorem residual_009 :
    target ℚ (Flag7Catalog.representative 9) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 9)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 9) G009V0.triangle_free,
    G009V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a009_0_5_orbit, a009_1_2_orbit, a009_3_4_orbit, G009V0.group_exact,
    G009V1.group_exact, G009V3.group_exact, G009V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_009 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 9)) ≤
      target ℚ (Flag7Catalog.representative 9) := by
  have h := residual_009
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
