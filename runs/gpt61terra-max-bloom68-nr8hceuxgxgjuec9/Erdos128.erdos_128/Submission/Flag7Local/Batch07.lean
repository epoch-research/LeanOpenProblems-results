import Submission.Flag7LocalCore
import Submission.Flag7Checks.G070V0
import Submission.Flag7Checks.G070V1
import Submission.Flag7Checks.G070V3
import Submission.Flag7Checks.G070V4
import Submission.Flag7Checks.G070V6
import Submission.Flag7Checks.G071V0
import Submission.Flag7Checks.G071V1
import Submission.Flag7Checks.G071V4
import Submission.Flag7Checks.G071V5
import Submission.Flag7Checks.G072V0
import Submission.Flag7Checks.G072V1
import Submission.Flag7Checks.G072V3
import Submission.Flag7Checks.G072V4
import Submission.Flag7Checks.G072V6
import Submission.Flag7Checks.G073V0
import Submission.Flag7Checks.G073V2
import Submission.Flag7Checks.G073V3
import Submission.Flag7Checks.G074V0
import Submission.Flag7Checks.G074V2
import Submission.Flag7Checks.G074V4
import Submission.Flag7Checks.G074V5
import Submission.Flag7Checks.G075V0
import Submission.Flag7Checks.G075V2
import Submission.Flag7Checks.G075V3
import Submission.Flag7Checks.G075V4
import Submission.Flag7Checks.G075V5
import Submission.Flag7Checks.G075V6
import Submission.Flag7Checks.G076V0
import Submission.Flag7Checks.G076V2
import Submission.Flag7Checks.G076V5
import Submission.Flag7Checks.G077V0
import Submission.Flag7Checks.G077V2
import Submission.Flag7Checks.G077V3
import Submission.Flag7Checks.G077V4
import Submission.Flag7Checks.G077V5
import Submission.Flag7Checks.G077V6
import Submission.Flag7Checks.G078V0
import Submission.Flag7Checks.G078V4
import Submission.Flag7Checks.G078V6
import Submission.Flag7Checks.G079V0
import Submission.Flag7Checks.G079V2
import Submission.Flag7Checks.G079V4
import Submission.Flag7Checks.G079V5
import Submission.Flag7Checks.G079V6

set_option Elab.async false

/-! # Exact residuals for representatives 70 through 79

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

/-- Exact residual coefficient on catalog representative 70. -/
theorem residual_070 :
    target ℚ (Flag7Catalog.representative 70) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 70)) = (1670200070698642563717590418296309293899457120046895124104988348225181 : ℚ) / 4567838522712658076062545258963129082975301980099564043923276800000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 70) G070V0.triangle_free,
    G070V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a070_1_2_orbit, a070_4_5_orbit, G070V0.group_exact, G070V1.group_exact,
    G070V3.group_exact, G070V4.group_exact, G070V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_070 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 70)) ≤
      target ℚ (Flag7Catalog.representative 70) := by
  have h := residual_070
  have hpos : (0 : ℚ) ≤ (1670200070698642563717590418296309293899457120046895124104988348225181 : ℚ) / 4567838522712658076062545258963129082975301980099564043923276800000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 71. -/
theorem residual_071 :
    target ℚ (Flag7Catalog.representative 71) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 71)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 71) G071V0.triangle_free,
    G071V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a071_0_2_orbit, a071_1_3_orbit, a071_4_6_orbit, G071V0.group_exact,
    G071V1.group_exact, G071V4.group_exact, G071V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_071 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 71)) ≤
      target ℚ (Flag7Catalog.representative 71) := by
  have h := residual_071
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 72. -/
theorem residual_072 :
    target ℚ (Flag7Catalog.representative 72) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 72)) = (8353285408126802850504309411177792778414965899620153975171973044204963 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 72) G072V0.triangle_free,
    G072V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a072_1_2_orbit, a072_4_5_orbit, G072V0.group_exact, G072V1.group_exact,
    G072V3.group_exact, G072V4.group_exact, G072V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_072 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 72)) ≤
      target ℚ (Flag7Catalog.representative 72) := by
  have h := residual_072
  have hpos : (0 : ℚ) ≤ (8353285408126802850504309411177792778414965899620153975171973044204963 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 73. -/
theorem residual_073 :
    target ℚ (Flag7Catalog.representative 73) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 73)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 73) G073V0.triangle_free,
    G073V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a073_0_1_orbit, a073_0_5_orbit, a073_0_6_orbit, a073_2_4_orbit,
    G073V0.group_exact, G073V2.group_exact, G073V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_073 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 73)) ≤
      target ℚ (Flag7Catalog.representative 73) := by
  have h := residual_073
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 74. -/
theorem residual_074 :
    target ℚ (Flag7Catalog.representative 74) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 74)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 74) G074V0.triangle_free,
    G074V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a074_0_1_orbit, a074_2_3_orbit, a074_5_6_orbit, G074V0.group_exact,
    G074V2.group_exact, G074V4.group_exact, G074V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_074 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 74)) ≤
      target ℚ (Flag7Catalog.representative 74) := by
  have h := residual_074
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 75. -/
theorem residual_075 :
    target ℚ (Flag7Catalog.representative 75) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 75)) = (21633966231614023198125453028078449392677928288554365947626037684909 : ℚ) / 59168892781252047617390482629056076204343289897662746682944000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 75) G075V0.triangle_free,
    G075V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a075_0_1_orbit, G075V0.group_exact, G075V2.group_exact, G075V3.group_exact,
    G075V4.group_exact, G075V5.group_exact, G075V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_075 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 75)) ≤
      target ℚ (Flag7Catalog.representative 75) := by
  have h := residual_075
  have hpos : (0 : ℚ) ≤ (21633966231614023198125453028078449392677928288554365947626037684909 : ℚ) / 59168892781252047617390482629056076204343289897662746682944000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 76. -/
theorem residual_076 :
    target ℚ (Flag7Catalog.representative 76) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 76)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 76) G076V0.triangle_free,
    G076V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a076_0_1_orbit, a076_0_4_orbit, a076_0_6_orbit, a076_2_3_orbit,
    G076V0.group_exact, G076V2.group_exact, G076V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_076 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 76)) ≤
      target ℚ (Flag7Catalog.representative 76) := by
  have h := residual_076
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 77. -/
theorem residual_077 :
    target ℚ (Flag7Catalog.representative 77) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 77)) = (436253990125934374449333262889188353470405202019939972221520384244437 : ℚ) / 1087580600645870970491082204515030734041738566690372391410304000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 77) G077V0.triangle_free,
    G077V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a077_0_1_orbit, G077V0.group_exact, G077V2.group_exact, G077V3.group_exact,
    G077V4.group_exact, G077V5.group_exact, G077V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_077 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 77)) ≤
      target ℚ (Flag7Catalog.representative 77) := by
  have h := residual_077
  have hpos : (0 : ℚ) ≤ (436253990125934374449333262889188353470405202019939972221520384244437 : ℚ) / 1087580600645870970491082204515030734041738566690372391410304000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 78. -/
theorem residual_078 :
    target ℚ (Flag7Catalog.representative 78) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 78)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 78) G078V0.triangle_free,
    G078V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a078_0_1_orbit, a078_0_2_orbit, a078_0_3_orbit, a078_4_5_orbit,
    G078V0.group_exact, G078V4.group_exact, G078V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_078 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 78)) ≤
      target ℚ (Flag7Catalog.representative 78) := by
  have h := residual_078
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 79. -/
theorem residual_079 :
    target ℚ (Flag7Catalog.representative 79) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 79)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 79) G079V0.triangle_free,
    G079V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a079_0_1_orbit, a079_2_3_orbit, G079V0.group_exact, G079V2.group_exact,
    G079V4.group_exact, G079V5.group_exact, G079V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_079 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 79)) ≤
      target ℚ (Flag7Catalog.representative 79) := by
  have h := residual_079
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
