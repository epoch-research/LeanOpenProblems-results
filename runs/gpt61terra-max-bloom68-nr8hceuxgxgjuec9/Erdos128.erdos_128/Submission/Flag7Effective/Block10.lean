import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block09

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 10

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block10
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 15) (Fin 14) ℤ :=
  !![-1, 0, 0, 0, 0, -1, -1, -1, 0, 0, -1, -1, -1, -1;
  2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

def intermediate : Matrix (Fin 15) (Fin 14) ℤ :=
  !![-41534290945, 124569582188, -137635603471, 127432086917, -140387900568, -39318708966, 42319027608, -46730652761, -144100491213, -135317056789, 36579254887, -33801892834, 8755834439, 4501291858;
  614012340444, -240338350252, -705025917036, -244969622742, -707956041422, -45017556178, 551440657526, -348188975404, 1196059896508, 1177842252058, -670673829858, -26941515410, 374834195132, -366396734362;
  -120169175126, 514493274412, -41372479216, 111464005561, -454586622605, 15422039875, 116655952124, -124871830656, -57435510754, -440458215948, 111502509552, -60811911191, -29274685025, -33022481741;
  -352512958518, -41372479216, 2022707106025, -455655152374, 1559905069531, 80798311038, -678460273476, 596412080875, -898830730417, -1289396062228, 595072492564, -3847756509, -384519882449, 284693589946;
  -122484811371, 111464005561, -455655152374, 521329068068, -46144315822, 12032878125, 115405458948, -129429737567, -477248279300, -70786073235, 109295722754, -57251938784, -24051797044, -30947861978;
  -353978020711, -454586622605, 1559905069531, -46144315822, 2040552769740, 85536062820, -680888899786, 598744538191, -1285883160177, -911530133872, 598124998809, -3084202738, -387976015722, 283909439705;
  -45017556178, 30844079750, 161596622076, 24065756250, 171072125640, 215533679990, 29169336092, -30807771586, 153950345112, 135506673790, 46559538906, 43759379168, -95548040286, -85011148174;
  551440657526, 233311904248, -1356920546952, 230810917896, -1361777799572, 29169336092, 900167894816, -675363836640, 1165929414148, 1157452843272, -665313738156, -102301516168, 407703477960, -530140330646;
  -348188975404, -249743661312, 1192824161750, -258859475134, 1197489076382, -30807771586, -675363836640, 625051883066, -687791519676, -706475261658, 559124676196, -28561907216, -379217308648, 371424545754;
  598029948254, -57435510754, -898830730417, -477248279300, -1285883160177, 76975172556, 582964707074, -343895759838, 2108342810817, 1614322349679, -687473418278, 5478921944, 286308989528, -374288070027;
  588921126029, -440458215948, -1289396062228, -70786073235, -911530133872, 67753336895, 578726421636, -353237630829, 1614322349679, 1994980758509, -688920287893, 12656677955, 296433667608, -367016254612;
  -670673829858, 223005019104, 1190144985128, 218591445508, 1196249997618, 46559538906, -665313738156, 559124676196, -1374946836556, -1377840575786, 907159995420, -106076454094, -541176121046, 397237422858;
  -26941515410, -121623822382, -7695513018, -114503877568, -6168405476, 43759379168, -102301516168, -28561907216, 10957843888, 25313355910, -106076454094, 169585671488, 59350078398, 58790049502;
  374834195132, -58549370050, -769039764898, -48103594088, -775952031444, -95548040286, 407703477960, -379217308648, 572617979056, 592867335216, -541176121046, 59350078398, 372469750990, -215927701378;
  -366396734362, -66044963482, 569387179892, -61895723956, 567818879410, -85011148174, -530140330646, 371424545754, -748576140054, -734032509224, 397237422858, 58790049502, -215927701378, 361021312730]

def expanded : Matrix (Fin 15) (Fin 15) ℤ :=
  !![69230136714, -83068581890, 124569582188, -137635603471, 127432086917, -140387900568, -78637417932, 84638055216, -93461305522, -144100491213, -135317056789, 73158509774, -67603785668, 17511668878, 9002583716;
  -83068581890, 1228024680888, -240338350252, -705025917036, -244969622742, -707956041422, -90035112356, 1102881315052, -696377950808, 1196059896508, 1177842252058, -1341347659716, -53883030820, 749668390264, -732793468724;
  124569582188, -240338350252, 514493274412, -41372479216, 111464005561, -454586622605, 30844079750, 233311904248, -249743661312, -57435510754, -440458215948, 223005019104, -121623822382, -58549370050, -66044963482;
  -137635603471, -705025917036, -41372479216, 2022707106025, -455655152374, 1559905069531, 161596622076, -1356920546952, 1192824161750, -898830730417, -1289396062228, 1190144985128, -7695513018, -769039764898, 569387179892;
  127432086917, -244969622742, 111464005561, -455655152374, 521329068068, -46144315822, 24065756250, 230810917896, -258859475134, -477248279300, -70786073235, 218591445508, -114503877568, -48103594088, -61895723956;
  -140387900568, -707956041422, -454586622605, 1559905069531, -46144315822, 2040552769740, 171072125640, -1361777799572, 1197489076382, -1285883160177, -911530133872, 1196249997618, -6168405476, -775952031444, 567818879410;
  -78637417932, -90035112356, 30844079750, 161596622076, 24065756250, 171072125640, 431067359980, 58338672184, -61615543172, 153950345112, 135506673790, 93119077812, 87518758336, -191096080572, -170022296348;
  84638055216, 1102881315052, 233311904248, -1356920546952, 230810917896, -1361777799572, 58338672184, 1800335789632, -1350727673280, 1165929414148, 1157452843272, -1330627476312, -204603032336, 815406955920, -1060280661292;
  -93461305522, -696377950808, -249743661312, 1192824161750, -258859475134, 1197489076382, -61615543172, -1350727673280, 1250103766132, -687791519676, -706475261658, 1118249352392, -57123814432, -758434617296, 742849091508;
  -144100491213, 1196059896508, -57435510754, -898830730417, -477248279300, -1285883160177, 153950345112, 1165929414148, -687791519676, 2108342810817, 1614322349679, -1374946836556, 10957843888, 572617979056, -748576140054;
  -135317056789, 1177842252058, -440458215948, -1289396062228, -70786073235, -911530133872, 135506673790, 1157452843272, -706475261658, 1614322349679, 1994980758509, -1377840575786, 25313355910, 592867335216, -734032509224;
  73158509774, -1341347659716, 223005019104, 1190144985128, 218591445508, 1196249997618, 93119077812, -1330627476312, 1118249352392, -1374946836556, -1377840575786, 1814319990840, -212152908188, -1082352242092, 794474845716;
  -67603785668, -53883030820, -121623822382, -7695513018, -114503877568, -6168405476, 87518758336, -204603032336, -57123814432, 10957843888, 25313355910, -212152908188, 339171342976, 118700156796, 117580099004;
  17511668878, 749668390264, -58549370050, -769039764898, -48103594088, -775952031444, -191096080572, 815406955920, -758434617296, 572617979056, 592867335216, -1082352242092, 118700156796, 744939501980, -431855402756;
  9002583716, -732793468724, -66044963482, 569387179892, -61895723956, 567818879410, -170022296348, -1060280661292, 742849091508, -748576140054, -734032509224, 794474845716, 117580099004, -431855402756, 722042625460]

theorem basisRow00 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 14,
    Flag7Data.Block10.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block10.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
  ext i j
  fin_cases i
  · exact basisRow00 j
  · exact basisRow01 j
  · exact basisRow02 j
  · exact basisRow03 j
  · exact basisRow04 j
  · exact basisRow05 j
  · exact basisRow06 j
  · exact basisRow07 j
  · exact basisRow08 j
  · exact basisRow09 j
  · exact basisRow10 j
  · exact basisRow11 j
  · exact basisRow12 j
  · exact basisRow13 j
  · exact basisRow14 j

theorem productRow00 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 14,
    (basisInt * Flag7Data.Block10.numerator) 14 j = intermediate 14 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block10.numerator = intermediate := by
  ext i j
  fin_cases i
  · exact productRow00 j
  · exact productRow01 j
  · exact productRow02 j
  · exact productRow03 j
  · exact productRow04 j
  · exact productRow05 j
  · exact productRow06 j
  · exact productRow07 j
  · exact productRow08 j
  · exact productRow09 j
  · exact productRow10 j
  · exact productRow11 j
  · exact productRow12 j
  · exact productRow13 j
  · exact productRow14 j

theorem expansionRow00 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 15,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel

theorem expansion_equal : intermediate * basisIntᵀ = expanded := by
  ext i j
  fin_cases i
  · exact expansionRow00 j
  · exact expansionRow01 j
  · exact expansionRow02 j
  · exact expansionRow03 j
  · exact expansionRow04 j
  · exact expansionRow05 j
  · exact expansionRow06 j
  · exact expansionRow07 j
  · exact expansionRow08 j
  · exact expansionRow09 j
  · exact expansionRow10 j
  · exact expansionRow11 j
  · exact expansionRow12 j
  · exact expansionRow13 j
  · exact expansionRow14 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block10.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block10.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block10.numerator expanded Flag7Data.Block10.basis
    Flag7Data.Block10.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block10
