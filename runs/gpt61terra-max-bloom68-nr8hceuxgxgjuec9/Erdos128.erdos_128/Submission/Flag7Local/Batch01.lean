import Submission.Flag7LocalCore
import Submission.Flag7Checks.G010V0
import Submission.Flag7Checks.G010V1
import Submission.Flag7Checks.G010V3
import Submission.Flag7Checks.G010V5
import Submission.Flag7Checks.G010V6
import Submission.Flag7Checks.G011V0
import Submission.Flag7Checks.G011V1
import Submission.Flag7Checks.G011V4
import Submission.Flag7Checks.G011V6
import Submission.Flag7Checks.G012V0
import Submission.Flag7Checks.G012V1
import Submission.Flag7Checks.G012V4
import Submission.Flag7Checks.G012V5
import Submission.Flag7Checks.G012V6
import Submission.Flag7Checks.G013V0
import Submission.Flag7Checks.G013V1
import Submission.Flag7Checks.G013V6
import Submission.Flag7Checks.G014V0
import Submission.Flag7Checks.G014V1
import Submission.Flag7Checks.G014V5
import Submission.Flag7Checks.G014V6
import Submission.Flag7Checks.G015V0
import Submission.Flag7Checks.G015V2
import Submission.Flag7Checks.G016V0
import Submission.Flag7Checks.G016V2
import Submission.Flag7Checks.G016V3
import Submission.Flag7Checks.G016V5
import Submission.Flag7Checks.G016V6
import Submission.Flag7Checks.G017V0
import Submission.Flag7Checks.G017V4
import Submission.Flag7Checks.G017V5
import Submission.Flag7Checks.G018V0
import Submission.Flag7Checks.G018V1
import Submission.Flag7Checks.G018V2
import Submission.Flag7Checks.G018V4
import Submission.Flag7Checks.G018V5
import Submission.Flag7Checks.G018V6
import Submission.Flag7Checks.G019V0
import Submission.Flag7Checks.G019V2
import Submission.Flag7Checks.G019V4
import Submission.Flag7Checks.G019V5
import Submission.Flag7Checks.G019V6

set_option Elab.async false

/-! # Exact residuals for representatives 10 through 19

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

/-- Exact residual coefficient on catalog representative 10. -/
theorem residual_010 :
    target ℚ (Flag7Catalog.representative 10) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 10)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 10) G010V0.triangle_free,
    G010V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a010_1_2_orbit, a010_3_4_orbit, G010V0.group_exact, G010V1.group_exact,
    G010V3.group_exact, G010V5.group_exact, G010V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_010 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 10)) ≤
      target ℚ (Flag7Catalog.representative 10) := by
  have h := residual_010
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 11. -/
theorem residual_011 :
    target ℚ (Flag7Catalog.representative 11) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 11)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 11) G011V0.triangle_free,
    G011V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a011_0_5_orbit, a011_1_2_orbit, a011_1_3_orbit, G011V0.group_exact,
    G011V1.group_exact, G011V4.group_exact, G011V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_011 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 11)) ≤
      target ℚ (Flag7Catalog.representative 11) := by
  have h := residual_011
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 12. -/
theorem residual_012 :
    target ℚ (Flag7Catalog.representative 12) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 12)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 12) G012V0.triangle_free,
    G012V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a012_1_2_orbit, a012_1_3_orbit, G012V0.group_exact, G012V1.group_exact,
    G012V4.group_exact, G012V5.group_exact, G012V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_012 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 12)) ≤
      target ℚ (Flag7Catalog.representative 12) := by
  have h := residual_012
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 13. -/
theorem residual_013 :
    target ℚ (Flag7Catalog.representative 13) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 13)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 13) G013V0.triangle_free,
    G013V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a013_0_5_orbit, a013_1_2_orbit, a013_1_3_orbit, a013_1_4_orbit,
    G013V0.group_exact, G013V1.group_exact, G013V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_013 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 13)) ≤
      target ℚ (Flag7Catalog.representative 13) := by
  have h := residual_013
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 14. -/
theorem residual_014 :
    target ℚ (Flag7Catalog.representative 14) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 14)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 14) G014V0.triangle_free,
    G014V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a014_1_2_orbit, a014_1_3_orbit, a014_1_4_orbit, G014V0.group_exact,
    G014V1.group_exact, G014V5.group_exact, G014V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_014 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 14)) ≤
      target ℚ (Flag7Catalog.representative 14) := by
  have h := residual_014
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 15. -/
theorem residual_015 :
    target ℚ (Flag7Catalog.representative 15) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 15)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 15) G015V0.triangle_free,
    G015V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a015_0_1_orbit, a015_0_5_orbit, a015_0_6_orbit, a015_2_3_orbit,
    a015_2_4_orbit, G015V0.group_exact, G015V2.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_015 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 15)) ≤
      target ℚ (Flag7Catalog.representative 15) := by
  have h := residual_015
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 16. -/
theorem residual_016 :
    target ℚ (Flag7Catalog.representative 16) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 16)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 16) G016V0.triangle_free,
    G016V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a016_0_1_orbit, a016_3_4_orbit, G016V0.group_exact, G016V2.group_exact,
    G016V3.group_exact, G016V5.group_exact, G016V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_016 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 16)) ≤
      target ℚ (Flag7Catalog.representative 16) := by
  have h := residual_016
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 17. -/
theorem residual_017 :
    target ℚ (Flag7Catalog.representative 17) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 17)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 17) G017V0.triangle_free,
    G017V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a017_0_1_orbit, a017_0_2_orbit, a017_0_3_orbit, a017_5_6_orbit,
    G017V0.group_exact, G017V4.group_exact, G017V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_017 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 17)) ≤
      target ℚ (Flag7Catalog.representative 17) := by
  have h := residual_017
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 18. -/
theorem residual_018 :
    target ℚ (Flag7Catalog.representative 18) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 18)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 18) G018V0.triangle_free,
    G018V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a018_2_3_orbit, G018V0.group_exact, G018V1.group_exact, G018V2.group_exact,
    G018V4.group_exact, G018V5.group_exact, G018V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_018 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 18)) ≤
      target ℚ (Flag7Catalog.representative 18) := by
  have h := residual_018
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 19. -/
theorem residual_019 :
    target ℚ (Flag7Catalog.representative 19) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 19)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 19) G019V0.triangle_free,
    G019V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a019_0_1_orbit, a019_2_3_orbit, G019V0.group_exact, G019V2.group_exact,
    G019V4.group_exact, G019V5.group_exact, G019V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_019 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 19)) ≤
      target ℚ (Flag7Catalog.representative 19) := by
  have h := residual_019
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
