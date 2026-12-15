import Submission.Flag7LocalCore
import Submission.Flag7Checks.G090V0
import Submission.Flag7Checks.G090V2
import Submission.Flag7Checks.G090V3
import Submission.Flag7Checks.G090V6
import Submission.Flag7Checks.G091V0
import Submission.Flag7Checks.G091V3
import Submission.Flag7Checks.G091V6
import Submission.Flag7Checks.G092V0
import Submission.Flag7Checks.G092V2
import Submission.Flag7Checks.G092V3
import Submission.Flag7Checks.G092V5
import Submission.Flag7Checks.G093V0
import Submission.Flag7Checks.G093V1
import Submission.Flag7Checks.G093V2
import Submission.Flag7Checks.G093V3
import Submission.Flag7Checks.G093V4
import Submission.Flag7Checks.G093V5
import Submission.Flag7Checks.G093V6
import Submission.Flag7Checks.G094V0
import Submission.Flag7Checks.G094V1
import Submission.Flag7Checks.G095V0
import Submission.Flag7Checks.G095V1
import Submission.Flag7Checks.G095V2
import Submission.Flag7Checks.G095V4
import Submission.Flag7Checks.G095V6
import Submission.Flag7Checks.G096V0
import Submission.Flag7Checks.G096V2
import Submission.Flag7Checks.G096V5
import Submission.Flag7Checks.G097V0
import Submission.Flag7Checks.G097V1
import Submission.Flag7Checks.G097V2
import Submission.Flag7Checks.G097V3
import Submission.Flag7Checks.G097V4
import Submission.Flag7Checks.G097V5
import Submission.Flag7Checks.G097V6
import Submission.Flag7Checks.G098V0
import Submission.Flag7Checks.G099V0
import Submission.Flag7Checks.G099V1
import Submission.Flag7Checks.G099V2
import Submission.Flag7Checks.G099V3

set_option Elab.async false

/-! # Exact residuals for representatives 90 through 99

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

/-- Exact residual coefficient on catalog representative 90. -/
theorem residual_090 :
    target ℚ (Flag7Catalog.representative 90) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 90)) = (13380697580832182124763283006229524252521259560455339903082813695030501 : ℚ) / 126884403408684946557292923860086918971536166113876778997868800000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 90) G090V0.triangle_free,
    G090V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a090_0_1_orbit, a090_2_5_orbit, a090_3_4_orbit, G090V0.group_exact,
    G090V2.group_exact, G090V3.group_exact, G090V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_090 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 90)) ≤
      target ℚ (Flag7Catalog.representative 90) := by
  have h := residual_090
  have hpos : (0 : ℚ) ≤ (13380697580832182124763283006229524252521259560455339903082813695030501 : ℚ) / 126884403408684946557292923860086918971536166113876778997868800000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 91. -/
theorem residual_091 :
    target ℚ (Flag7Catalog.representative 91) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 91)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 91) G091V0.triangle_free,
    G091V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a091_0_1_orbit, a091_0_2_orbit, a091_3_4_orbit, a091_3_5_orbit,
    G091V0.group_exact, G091V3.group_exact, G091V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_091 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 91)) ≤
      target ℚ (Flag7Catalog.representative 91) := by
  have h := residual_091
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 92. -/
theorem residual_092 :
    target ℚ (Flag7Catalog.representative 92) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 92)) = (5782526117826418216686847136057794974822245918426915741081060205725461 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 92) G092V0.triangle_free,
    G092V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a092_0_1_orbit, a092_3_4_orbit, a092_5_6_orbit, G092V0.group_exact,
    G092V2.group_exact, G092V3.group_exact, G092V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_092 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 92)) ≤
      target ℚ (Flag7Catalog.representative 92) := by
  have h := residual_092
  have hpos : (0 : ℚ) ≤ (5782526117826418216686847136057794974822245918426915741081060205725461 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 93. -/
theorem residual_093 :
    target ℚ (Flag7Catalog.representative 93) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 93)) = (3342006112226726271968155141916921151789666055527665786340157799350979 : ℚ) / 9135677045425316152125090517926258165950603960199128087846553600000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 93) G093V0.triangle_free,
    G093V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [G093V0.group_exact, G093V1.group_exact, G093V2.group_exact, G093V3.group_exact,
    G093V4.group_exact, G093V5.group_exact, G093V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_093 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 93)) ≤
      target ℚ (Flag7Catalog.representative 93) := by
  have h := residual_093
  have hpos : (0 : ℚ) ≤ (3342006112226726271968155141916921151789666055527665786340157799350979 : ℚ) / 9135677045425316152125090517926258165950603960199128087846553600000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 94. -/
theorem residual_094 :
    target ℚ (Flag7Catalog.representative 94) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 94)) = (11763151950902088671544797677426614756731633020528282710263698038833 : ℚ) / 31721100852171236639323230965021729742884041528469194749467200000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 94) G094V0.triangle_free,
    G094V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a094_0_2_orbit, a094_0_3_orbit, a094_0_5_orbit, a094_0_6_orbit,
    a094_1_4_orbit, G094V0.group_exact, G094V1.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_094 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 94)) ≤
      target ℚ (Flag7Catalog.representative 94) := by
  have h := residual_094
  have hpos : (0 : ℚ) ≤ (11763151950902088671544797677426614756731633020528282710263698038833 : ℚ) / 31721100852171236639323230965021729742884041528469194749467200000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 95. -/
theorem residual_095 :
    target ℚ (Flag7Catalog.representative 95) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 95)) = (1950370030587493732713622941577927786521138938557293604213295978247186653 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 95) G095V0.triangle_free,
    G095V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a095_0_5_orbit, a095_2_3_orbit, G095V0.group_exact, G095V1.group_exact,
    G095V2.group_exact, G095V4.group_exact, G095V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_095 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 95)) ≤
      target ℚ (Flag7Catalog.representative 95) := by
  have h := residual_095
  have hpos : (0 : ℚ) ≤ (1950370030587493732713622941577927786521138938557293604213295978247186653 : ℚ) / 11419596306781645190156363147407822707438254950248910109808192000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 96. -/
theorem residual_096 :
    target ℚ (Flag7Catalog.representative 96) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 96)) = (0 : ℚ) / 1 := by
  rw [target_eq_subsetTarget _ (representative_simple 96) G096V0.triangle_free,
    G096V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a096_0_1_orbit, a096_0_3_orbit, a096_0_4_orbit, a096_5_6_orbit,
    G096V0.group_exact, G096V2.group_exact, G096V5.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_096 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 96)) ≤
      target ℚ (Flag7Catalog.representative 96) := by
  have h := residual_096
  have hpos : (0 : ℚ) ≤ (0 : ℚ) / 1 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 97. -/
theorem residual_097 :
    target ℚ (Flag7Catalog.representative 97) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 97)) = (1690417176740919455848291817975070217413627834825877548707529326170151 : ℚ) / 4567838522712658076062545258963129082975301980099564043923276800000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 97) G097V0.triangle_free,
    G097V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [G097V0.group_exact, G097V1.group_exact, G097V2.group_exact, G097V3.group_exact,
    G097V4.group_exact, G097V5.group_exact, G097V6.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_097 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 97)) ≤
      target ℚ (Flag7Catalog.representative 97) := by
  have h := residual_097
  have hpos : (0 : ℚ) ≤ (1690417176740919455848291817975070217413627834825877548707529326170151 : ℚ) / 4567838522712658076062545258963129082975301980099564043923276800000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 98. -/
theorem residual_098 :
    target ℚ (Flag7Catalog.representative 98) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 98)) = (4653569164851013442712930507672882040440631345998934250454846643112667281 : ℚ) / 3262741801937612911473246613545092202125215700071117174230912000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 98) G098V0.triangle_free,
    G098V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a098_0_1_orbit, a098_0_2_orbit, a098_0_3_orbit, a098_0_4_orbit,
    a098_0_5_orbit, a098_0_6_orbit, G098V0.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_098 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 98)) ≤
      target ℚ (Flag7Catalog.representative 98) := by
  have h := residual_098
  have hpos : (0 : ℚ) ≤ (4653569164851013442712930507672882040440631345998934250454846643112667281 : ℚ) / 3262741801937612911473246613545092202125215700071117174230912000000000000 := by norm_num
  linarith

/-- Exact residual coefficient on catalog representative 99. -/
theorem residual_099 :
    target ℚ (Flag7Catalog.representative 99) -
      (∑ b, (blocks b).coefficient (Flag7Catalog.representative 99)) = (2788589704144511237659000271538267383600042831645284240807959539955342893 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by
  rw [target_eq_subsetTarget _ (representative_simple 99) G099V0.triangle_free,
    G099V0.target_exact, total_sos_ordered, orderedNumerator_seven]
  simp only [a099_1_6_orbit, a099_2_5_orbit, a099_3_4_orbit, G099V0.group_exact,
    G099V1.group_exact, G099V2.group_exact, G099V3.group_exact]
  norm_num [commonDenominator]

/-- The residual on this representative is nonnegative. -/
theorem local_099 :
    (∑ b, (blocks b).coefficient (Flag7Catalog.representative 99)) ≤
      target ℚ (Flag7Catalog.representative 99) := by
  have h := residual_099
  have hpos : (0 : ℚ) ≤ (2788589704144511237659000271538267383600042831645284240807959539955342893 : ℚ) / 22839192613563290380312726294815645414876509900497820219616384000000000000 := by norm_num
  linarith

end FiniteFlagAlgebra.Flag7Local
