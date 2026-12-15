import Submission.Flag7LocalCore
import Submission.Flag7Checks.G020V0
import Submission.Flag7Checks.G020V2
import Submission.Flag7Checks.G020V5
import Submission.Flag7Checks.G020V6
import Submission.Flag7Checks.G021V0
import Submission.Flag7Checks.G021V1
import Submission.Flag7Checks.G021V2
import Submission.Flag7Checks.G021V5
import Submission.Flag7Checks.G021V6
import Submission.Flag7Checks.G022V0
import Submission.Flag7Checks.G022V2
import Submission.Flag7Checks.G022V5
import Submission.Flag7Checks.G022V6
import Submission.Flag7Checks.G023V0
import Submission.Flag7Checks.G023V4
import Submission.Flag7Checks.G023V5
import Submission.Flag7Checks.G024V0
import Submission.Flag7Checks.G024V2
import Submission.Flag7Checks.G024V5
import Submission.Flag7Checks.G024V6
import Submission.Flag7Checks.G025V0
import Submission.Flag7Checks.G025V3
import Submission.Flag7Checks.G025V5
import Submission.Flag7Checks.G026V0
import Submission.Flag7Checks.G026V2
import Submission.Flag7Checks.G026V4
import Submission.Flag7Checks.G026V5
import Submission.Flag7Checks.G027V0
import Submission.Flag7Checks.G027V3
import Submission.Flag7Checks.G027V4
import Submission.Flag7Checks.G027V5
import Submission.Flag7Checks.G027V6
import Submission.Flag7Checks.G028V0
import Submission.Flag7Checks.G028V1
import Submission.Flag7Checks.G028V5
import Submission.Flag7Checks.G029V0
import Submission.Flag7Checks.G029V2
import Submission.Flag7Checks.G029V3
import Submission.Flag7Checks.G029V5
import Submission.Flag7Checks.G029V6

set_option Elab.async false

/-! # Exact residuals for representatives 20 through 29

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

/-- Exact residual coefficient on catalog representative 20. -/
theorem residual_020 :
    target ℚ (Flag7Catalog.representative 20) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 20)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 20) G020V0.triangle_free,
    G020V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a020_0_1_orbit, a020_2_3_orbit, a020_2_4_orbit, G020V0.group_exact,
    G020V2.group_exact, G020V5.group_exact, G020V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_020 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 20)) ≤
      target ℚ (Flag7Catalog.representative 20) := by
  have h := residual_020
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 21. -/
theorem residual_021 :
    target ℚ (Flag7Catalog.representative 21) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 21)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 21) G021V0.triangle_free,
    G021V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a021_2_3_orbit, a021_2_4_orbit, G021V0.group_exact, G021V1.group_exact,
    G021V2.group_exact, G021V5.group_exact, G021V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_021 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 21)) ≤
      target ℚ (Flag7Catalog.representative 21) := by
  have h := residual_021
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 22. -/
theorem residual_022 :
    target ℚ (Flag7Catalog.representative 22) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 22)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 22) G022V0.triangle_free,
    G022V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a022_0_1_orbit, a022_2_3_orbit, a022_2_4_orbit, G022V0.group_exact,
    G022V2.group_exact, G022V5.group_exact, G022V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_022 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 22)) ≤
      target ℚ (Flag7Catalog.representative 22) := by
  have h := residual_022
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 23. -/
theorem residual_023 :
    target ℚ (Flag7Catalog.representative 23) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 23)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 23) G023V0.triangle_free,
    G023V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a023_0_1_orbit, a023_0_2_orbit, a023_0_3_orbit, a023_5_6_orbit,
    G023V0.group_exact, G023V4.group_exact, G023V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_023 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 23)) ≤
      target ℚ (Flag7Catalog.representative 23) := by
  have h := residual_023
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 24. -/
theorem residual_024 :
    target ℚ (Flag7Catalog.representative 24) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 24)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 24) G024V0.triangle_free,
    G024V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a024_0_1_orbit, a024_2_3_orbit, a024_2_4_orbit, G024V0.group_exact,
    G024V2.group_exact, G024V5.group_exact, G024V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_024 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 24)) ≤
      target ℚ (Flag7Catalog.representative 24) := by
  have h := residual_024
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 25. -/
theorem residual_025 :
    target ℚ (Flag7Catalog.representative 25) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 25)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 25) G025V0.triangle_free,
    G025V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a025_0_1_orbit, a025_0_2_orbit, a025_3_4_orbit, a025_5_6_orbit,
    G025V0.group_exact, G025V3.group_exact, G025V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_025 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 25)) ≤
      target ℚ (Flag7Catalog.representative 25) := by
  have h := residual_025
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 26. -/
theorem residual_026 :
    target ℚ (Flag7Catalog.representative 26) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 26)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 26) G026V0.triangle_free,
    G026V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a026_0_1_orbit, a026_2_3_orbit, a026_5_6_orbit, G026V0.group_exact,
    G026V2.group_exact, G026V4.group_exact, G026V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_026 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 26)) ≤
      target ℚ (Flag7Catalog.representative 26) := by
  have h := residual_026
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 27. -/
theorem residual_027 :
    target ℚ (Flag7Catalog.representative 27) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 27)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 27) G027V0.triangle_free,
    G027V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a027_0_1_orbit, a027_0_2_orbit, G027V0.group_exact, G027V3.group_exact,
    G027V4.group_exact, G027V5.group_exact, G027V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_027 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 27)) ≤
      target ℚ (Flag7Catalog.representative 27) := by
  have h := residual_027
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 28. -/
theorem residual_028 :
    target ℚ (Flag7Catalog.representative 28) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 28)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 28) G028V0.triangle_free,
    G028V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a028_1_2_orbit, a028_1_3_orbit, a028_1_4_orbit, a028_5_6_orbit,
    G028V0.group_exact, G028V1.group_exact, G028V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_028 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 28)) ≤
      target ℚ (Flag7Catalog.representative 28) := by
  have h := residual_028
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 29. -/
theorem residual_029 :
    target ℚ (Flag7Catalog.representative 29) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 29)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 29) G029V0.triangle_free,
    G029V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a029_0_1_orbit, a029_3_4_orbit, G029V0.group_exact, G029V2.group_exact,
    G029V3.group_exact, G029V5.group_exact, G029V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_029 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 29)) ≤
      target ℚ (Flag7Catalog.representative 29) := by
  have h := residual_029
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
