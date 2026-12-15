import Submission.Flag7LocalCore
import Submission.Flag7Checks.G040V0
import Submission.Flag7Checks.G040V1
import Submission.Flag7Checks.G040V2
import Submission.Flag7Checks.G040V4
import Submission.Flag7Checks.G040V6
import Submission.Flag7Checks.G041V0
import Submission.Flag7Checks.G041V2
import Submission.Flag7Checks.G041V4
import Submission.Flag7Checks.G041V6
import Submission.Flag7Checks.G042V0
import Submission.Flag7Checks.G042V1
import Submission.Flag7Checks.G042V2
import Submission.Flag7Checks.G042V3
import Submission.Flag7Checks.G043V0
import Submission.Flag7Checks.G043V1
import Submission.Flag7Checks.G043V2
import Submission.Flag7Checks.G043V4
import Submission.Flag7Checks.G043V5
import Submission.Flag7Checks.G043V6
import Submission.Flag7Checks.G044V0
import Submission.Flag7Checks.G044V1
import Submission.Flag7Checks.G044V2
import Submission.Flag7Checks.G044V4
import Submission.Flag7Checks.G044V5
import Submission.Flag7Checks.G044V6
import Submission.Flag7Checks.G045V0
import Submission.Flag7Checks.G045V2
import Submission.Flag7Checks.G046V0
import Submission.Flag7Checks.G046V1
import Submission.Flag7Checks.G046V2
import Submission.Flag7Checks.G046V3
import Submission.Flag7Checks.G046V6
import Submission.Flag7Checks.G047V0
import Submission.Flag7Checks.G047V1
import Submission.Flag7Checks.G047V2
import Submission.Flag7Checks.G047V6
import Submission.Flag7Checks.G048V0
import Submission.Flag7Checks.G048V1
import Submission.Flag7Checks.G048V2
import Submission.Flag7Checks.G048V3
import Submission.Flag7Checks.G049V0
import Submission.Flag7Checks.G049V1
import Submission.Flag7Checks.G049V3

set_option Elab.async false

/-! # Exact residuals for representatives 40 through 49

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

/-- Exact residual coefficient on catalog representative 40. -/
theorem residual_040 :
    target ℚ (Flag7Catalog.representative 40) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 40)) = (598399303935351865055069600294392585362227814929285435010555512596183 : ℚ) / 1631370900968806455736623306772546101062607850035558587115456000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 40) G040V0.triangle_free,
    G040V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a040_1_5_orbit, a040_2_3_orbit, G040V0.group_exact, G040V1.group_exact,
    G040V2.group_exact, G040V4.group_exact, G040V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_040 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 40)) ≤
      target ℚ (Flag7Catalog.representative 40) := by
  have h := residual_040
  have hpos : (0 : ℚ) ≤ (598399303935351865055069600294392585362227814929285435010555512596183 : ℚ) / 1631370900968806455736623306772546101062607850035558587115456000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 41. -/
theorem residual_041 :
    target ℚ (Flag7Catalog.representative 41) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 41)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 41) G041V0.triangle_free,
    G041V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a041_0_1_orbit, a041_2_3_orbit, a041_4_5_orbit, G041V0.group_exact,
    G041V2.group_exact, G041V4.group_exact, G041V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_041 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 41)) ≤
      target ℚ (Flag7Catalog.representative 41) := by
  have h := residual_041
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 42. -/
theorem residual_042 :
    target ℚ (Flag7Catalog.representative 42) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 42)) = (88865907594853888534844372053449542048481261965526891834890765856940463 : ℚ) / 1427449538347705648769545393425977838429781868781113763726024000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 42) G042V0.triangle_free,
    G042V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a042_0_6_orbit, a042_1_5_orbit, a042_2_4_orbit, G042V0.group_exact,
    G042V1.group_exact, G042V2.group_exact, G042V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_042 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 42)) ≤
      target ℚ (Flag7Catalog.representative 42) := by
  have h := residual_042
  have hpos : (0 : ℚ) ≤ (88865907594853888534844372053449542048481261965526891834890765856940463 : ℚ) / 1427449538347705648769545393425977838429781868781113763726024000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 43. -/
theorem residual_043 :
    target ℚ (Flag7Catalog.representative 43) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 43)) = (1878120232249775170578389419695526280975241395432727537846919110215189 : ℚ) / 182713540908506323042501810358525163319012079203982561756931072000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 43) G043V0.triangle_free,
    G043V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a043_2_3_orbit, G043V0.group_exact, G043V1.group_exact, G043V2.group_exact,
    G043V4.group_exact, G043V5.group_exact, G043V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_043 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 43)) ≤
      target ℚ (Flag7Catalog.representative 43) := by
  have h := residual_043
  have hpos : (0 : ℚ) ≤ (1878120232249775170578389419695526280975241395432727537846919110215189 : ℚ) / 182713540908506323042501810358525163319012079203982561756931072000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 44. -/
theorem residual_044 :
    target ℚ (Flag7Catalog.representative 44) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 44)) = (8349901716761783606162132441045618325015614803750898711658747931678939 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 44) G044V0.triangle_free,
    G044V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a044_2_3_orbit, G044V0.group_exact, G044V1.group_exact, G044V2.group_exact,
    G044V4.group_exact, G044V5.group_exact, G044V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_044 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 44)) ≤
      target ℚ (Flag7Catalog.representative 44) := by
  have h := residual_044
  have hpos : (0 : ℚ) ≤ (8349901716761783606162132441045618325015614803750898711658747931678939 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 45. -/
theorem residual_045 :
    target ℚ (Flag7Catalog.representative 45) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 45)) = (167005371717732078844622505031890167823224819360519458985730986191669 : ℚ) / 456783852271265807606254525896312908297530198009956404392327680000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 45) G045V0.triangle_free,
    G045V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a045_0_1_orbit, a045_0_4_orbit, a045_0_5_orbit, a045_0_6_orbit,
    a045_2_3_orbit, G045V0.group_exact, G045V2.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_045 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 45)) ≤
      target ℚ (Flag7Catalog.representative 45) := by
  have h := residual_045
  have hpos : (0 : ℚ) ≤ (167005371717732078844622505031890167823224819360519458985730986191669 : ℚ) / 456783852271265807606254525896312908297530198009956404392327680000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 46. -/
theorem residual_046 :
    target ℚ (Flag7Catalog.representative 46) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 46)) = (8349835241419702624025547577479200365072872691308133084973570871473273 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 46) G046V0.triangle_free,
    G046V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a046_0_5_orbit, a046_1_4_orbit, G046V0.group_exact, G046V1.group_exact,
    G046V2.group_exact, G046V3.group_exact, G046V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_046 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 46)) ≤
      target ℚ (Flag7Catalog.representative 46) := by
  have h := residual_046
  have hpos : (0 : ℚ) ≤ (8349835241419702624025547577479200365072872691308133084973570871473273 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 47. -/
theorem residual_047 :
    target ℚ (Flag7Catalog.representative 47) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 47)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 47) G047V0.triangle_free,
    G047V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a047_0_5_orbit, a047_1_4_orbit, a047_2_3_orbit, G047V0.group_exact,
    G047V1.group_exact, G047V2.group_exact, G047V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_047 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 47)) ≤
      target ℚ (Flag7Catalog.representative 47) := by
  have h := residual_047
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 48. -/
theorem residual_048 :
    target ℚ (Flag7Catalog.representative 48) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 48)) = (2232874818868509393134281251250894040036471151221721601752506771619181 : ℚ) / 3806532102260548396718787715802607569146084983416303369936064000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 48) G048V0.triangle_free,
    G048V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a048_0_5_orbit, a048_1_6_orbit, a048_2_4_orbit, G048V0.group_exact,
    G048V1.group_exact, G048V2.group_exact, G048V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_048 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 48)) ≤
      target ℚ (Flag7Catalog.representative 48) := by
  have h := residual_048
  have hpos : (0 : ℚ) ≤ (2232874818868509393134281251250894040036471151221721601752506771619181 : ℚ) / 3806532102260548396718787715802607569146084983416303369936064000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 49. -/
theorem residual_049 :
    target ℚ (Flag7Catalog.representative 49) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 49)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 49) G049V0.triangle_free,
    G049V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a049_0_4_orbit, a049_1_2_orbit, a049_1_5_orbit, a049_1_6_orbit,
    G049V0.group_exact, G049V1.group_exact, G049V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_049 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 49)) ≤
      target ℚ (Flag7Catalog.representative 49) := by
  have h := residual_049
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
