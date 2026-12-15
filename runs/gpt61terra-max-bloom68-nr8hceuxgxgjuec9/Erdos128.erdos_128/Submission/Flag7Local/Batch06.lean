import Submission.Flag7LocalCore
import Submission.Flag7Checks.G060V0
import Submission.Flag7Checks.G060V1
import Submission.Flag7Checks.G060V3
import Submission.Flag7Checks.G060V4
import Submission.Flag7Checks.G060V5
import Submission.Flag7Checks.G060V6
import Submission.Flag7Checks.G061V0
import Submission.Flag7Checks.G061V1
import Submission.Flag7Checks.G061V5
import Submission.Flag7Checks.G062V0
import Submission.Flag7Checks.G062V1
import Submission.Flag7Checks.G062V4
import Submission.Flag7Checks.G062V5
import Submission.Flag7Checks.G062V6
import Submission.Flag7Checks.G063V0
import Submission.Flag7Checks.G063V1
import Submission.Flag7Checks.G063V4
import Submission.Flag7Checks.G063V5
import Submission.Flag7Checks.G064V0
import Submission.Flag7Checks.G064V1
import Submission.Flag7Checks.G064V5
import Submission.Flag7Checks.G065V0
import Submission.Flag7Checks.G065V2
import Submission.Flag7Checks.G065V3
import Submission.Flag7Checks.G065V4
import Submission.Flag7Checks.G065V6
import Submission.Flag7Checks.G066V0
import Submission.Flag7Checks.G066V2
import Submission.Flag7Checks.G066V4
import Submission.Flag7Checks.G066V6
import Submission.Flag7Checks.G067V0
import Submission.Flag7Checks.G067V3
import Submission.Flag7Checks.G068V0
import Submission.Flag7Checks.G068V1
import Submission.Flag7Checks.G068V3
import Submission.Flag7Checks.G069V0
import Submission.Flag7Checks.G069V1
import Submission.Flag7Checks.G069V3
import Submission.Flag7Checks.G069V4
import Submission.Flag7Checks.G069V6

set_option Elab.async false

/-! # Exact residuals for representatives 60 through 69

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

/-- Exact residual coefficient on catalog representative 60. -/
theorem residual_060 :
    target ℚ (Flag7Catalog.representative 60) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 60)) = (9161172214578660995493785919389470514658957232540193994475809528465319 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 60) G060V0.triangle_free,
    G060V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a060_1_2_orbit, G060V0.group_exact, G060V1.group_exact, G060V3.group_exact,
    G060V4.group_exact, G060V5.group_exact, G060V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_060 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 60)) ≤
      target ℚ (Flag7Catalog.representative 60) := by
  have h := residual_060
  have hpos : (0 : ℚ) ≤ (9161172214578660995493785919389470514658957232540193994475809528465319 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 61. -/
theorem residual_061 :
    target ℚ (Flag7Catalog.representative 61) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 61)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 61) G061V0.triangle_free,
    G061V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a061_0_4_orbit, a061_1_2_orbit, a061_1_3_orbit, a061_5_6_orbit,
    G061V0.group_exact, G061V1.group_exact, G061V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_061 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 61)) ≤
      target ℚ (Flag7Catalog.representative 61) := by
  have h := residual_061
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 62. -/
theorem residual_062 :
    target ℚ (Flag7Catalog.representative 62) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 62)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 62) G062V0.triangle_free,
    G062V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a062_1_2_orbit, a062_1_3_orbit, G062V0.group_exact, G062V1.group_exact,
    G062V4.group_exact, G062V5.group_exact, G062V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_062 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 62)) ≤
      target ℚ (Flag7Catalog.representative 62) := by
  have h := residual_062
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 63. -/
theorem residual_063 :
    target ℚ (Flag7Catalog.representative 63) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 63)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 63) G063V0.triangle_free,
    G063V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a063_1_2_orbit, a063_1_3_orbit, a063_5_6_orbit, G063V0.group_exact,
    G063V1.group_exact, G063V4.group_exact, G063V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_063 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 63)) ≤
      target ℚ (Flag7Catalog.representative 63) := by
  have h := residual_063
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 64. -/
theorem residual_064 :
    target ℚ (Flag7Catalog.representative 64) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 64)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 64) G064V0.triangle_free,
    G064V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a064_0_4_orbit, a064_1_2_orbit, a064_1_3_orbit, a064_5_6_orbit,
    G064V0.group_exact, G064V1.group_exact, G064V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_064 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 64)) ≤
      target ℚ (Flag7Catalog.representative 64) := by
  have h := residual_064
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 65. -/
theorem residual_065 :
    target ℚ (Flag7Catalog.representative 65) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 65)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 65) G065V0.triangle_free,
    G065V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a065_0_1_orbit, a065_4_5_orbit, G065V0.group_exact, G065V2.group_exact,
    G065V3.group_exact, G065V4.group_exact, G065V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_065 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 65)) ≤
      target ℚ (Flag7Catalog.representative 65) := by
  have h := residual_065
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 66. -/
theorem residual_066 :
    target ℚ (Flag7Catalog.representative 66) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 66)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 66) G066V0.triangle_free,
    G066V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a066_0_1_orbit, a066_2_3_orbit, a066_4_5_orbit, G066V0.group_exact,
    G066V2.group_exact, G066V4.group_exact, G066V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_066 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 66)) ≤
      target ℚ (Flag7Catalog.representative 66) := by
  have h := residual_066
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 67. -/
theorem residual_067 :
    target ℚ (Flag7Catalog.representative 67) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 67)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 67) G067V0.triangle_free,
    G067V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a067_0_1_orbit, a067_0_2_orbit, a067_0_4_orbit, a067_0_5_orbit,
    a067_0_6_orbit, G067V0.group_exact, G067V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_067 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 67)) ≤
      target ℚ (Flag7Catalog.representative 67) := by
  have h := residual_067
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 68. -/
theorem residual_068 :
    target ℚ (Flag7Catalog.representative 68) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 68)) = (139628833740821897555207024515641380829636733179913267058093785097903 : ℚ) / 380653210226054839671878771580260756914608498341630336993606400000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 68) G068V0.triangle_free,
    G068V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a068_0_6_orbit, a068_1_2_orbit, a068_1_4_orbit, a068_1_5_orbit,
    G068V0.group_exact, G068V1.group_exact, G068V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_068 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 68)) ≤
      target ℚ (Flag7Catalog.representative 68) := by
  have h := residual_068
  have hpos : (0 : ℚ) ≤ (139628833740821897555207024515641380829636733179913267058093785097903 : ℚ) / 380653210226054839671878771580260756914608498341630336993606400000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 69. -/
theorem residual_069 :
    target ℚ (Flag7Catalog.representative 69) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 69)) = (9090439943865782905569619826385708451370380463500683578249686148507587 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 69) G069V0.triangle_free,
    G069V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a069_1_2_orbit, a069_4_5_orbit, G069V0.group_exact, G069V1.group_exact,
    G069V3.group_exact, G069V4.group_exact, G069V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_069 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 69)) ≤
      target ℚ (Flag7Catalog.representative 69) := by
  have h := residual_069
  have hpos : (0 : ℚ) ≤ (9090439943865782905569619826385708451370380463500683578249686148507587 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
