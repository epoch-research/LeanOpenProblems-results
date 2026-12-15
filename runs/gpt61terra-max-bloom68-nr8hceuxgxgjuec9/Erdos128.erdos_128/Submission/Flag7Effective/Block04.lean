import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block03

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 4

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block04
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 24) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 1;
  0, 0, 0, 0, 0, 0, 1, -2, -1, 0, 0, 0, 0, 0, 0, -2;
  0, 0, 0, 0, -1, 0, 0, 1, 1, -1, 0, 0, 0, 0, -1, 2;
  0, 0, 0, 0, 0, -1, 1, -1, -2, 1, 0, 0, 0, 0, 1, -3;
  0, 0, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, -1, 0, 2;
  0, 0, 0, -1, 0, 0, 1, -1, -2, 0, 1, 0, 0, 1, 0, -3;
  -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 2;
  0, -1, 0, 0, 0, 0, 1, -1, -2, 0, 0, 1, 1, 0, 0, -3;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

def intermediate : Matrix (Fin 24) (Fin 16) ℤ :=
  !![-780795, -1067660, 18574, -305624, 5927, -318329, -10147802, 2825711, -10749889, -1074483, -1087118, -325104, -1018423, -256383, -269047, 2874883;
  -8319054451, 40622492342, -16960694689, 31981210816, -17062531655, 31879373268, -25697491817, 23227808857, -23242408599, -31881523697, -31983351816, -40623672891, -31561864353, -40202201162, -40304028752, -48936099775;
  -29609582627, -38245962593, 47359930581, 38720068141, -59402833831, -68030100988, 17585556820, 8945603362, -8945168014, 68019586471, -38718783315, 38247140049, -38552399189, 38413525769, -68336446463, 8639116649;
  -37926341414, 2377298744, 30400541538, 70701082003, -76453533238, -36153593063, -8112598991, 32187711927, -32188043971, 36147816666, -70700475630, -2376864169, -70112644597, -1789047190, -108623665013, -40301434503;
  -29528469601, -38266677831, -59321819568, -68050896672, 47396311847, 38654629553, 17621948690, 8880169663, -8879698095, -38653314604, 68040404695, 38267839232, -38405815562, -68189976808, 38515337798, 8740929542;
  -37845232779, 2356577483, -76270689276, -36072559970, 30335088701, 70533806969, -8076207134, 32122276572, -32122572399, -70533180025, 36066815688, -2356158941, -69966063717, -108375373323, -1789058289, -40199619967;
  -59154647080, -76524975678, -11941198610, -29319865217, -11985925278, -29364601833, 35210054535, 17827835584, -17827746758, 29367020328, 29322276160, 76513434875, -76970489898, -29765427585, -29810178915, 17382168861;
  -67462368446, -35905459444, -28898498877, 2663465776, -29045047086, 2516906914, 9510211976, 41069151855, -41069249737, -2515960263, -2662517105, 35899186077, -108514670312, -69964798252, -70111361785, -31559314130;
  76057114340, 67704564589, 46419326693, 38099039090, 46500430273, 38180157171, 16892410972, 8572087677, -8571794931, -38178982576, -38097864583, -67714925763, 67451836249, 37846385237, 37927512676, 8319542500;
  67704564589, 108355724219, 29459948712, 70080005322, 29439223557, 70059293978, -8805726676, 31814155680, -31814630346, -70058807427, -70079509310, -108321701431, 35899737822, -2356136269, -2376828235, -40620950016;
  46419326693, 29459948712, 93813833631, 76818253131, -12881821277, -29839072924, 34480500803, 17519753230, -17519843262, 29841351059, -76829673497, -29457514336, 28900828515, 76259101696, -30398018101, 16960766147;
  38099039090, 70080005322, 76818253131, 108827848482, -29940897805, 2042392632, 8780708448, 40761031331, -40761308016, -2041586368, -108795161724, -70078172197, -2662535375, 36066271566, -70699117667, -31980628507;
  46500430273, 29439223557, -12881821277, -29940897805, 93931217449, 76833831086, 34516890378, 17454316816, -17454370577, -76845221229, 29943198438, -29436805236, 29047405458, -30332583791, 76441942828, 17062579489;
  38180157171, 70059293978, -29839072924, 2042392632, 76833831086, 108741619195, 8817102600, 40695598691, -40695839210, -108708911846, -2041554331, -70057476886, -2515947811, -70531871657, 36147312389, -31878814420;
  16892410972, -8805726676, 34480500803, 8780708448, 34516890378, 8817102600, 52113668909, 26400921517, -26395881488, -8810978963, -8774592478, 8811852943, -9504079241, 8082382194, 8118770974, 25702599590;
  8572087677, 31814155680, 17519753230, 40761031331, 17454316816, 40695598691, 26400921517, 49651674711, -49634381796, -40693152795, -40758583426, -31811861190, -41066624122, -32119901518, -32185329434, -23247927483;
  -8571794931, -31814630346, -17519843262, -40761308016, -17454370577, -40695839210, -26395881488, -49634381796, 49659789865, 40694651626, 40760118530, 31812470156, 41067980440, 32120331734, 32185795872, 23227750419;
  -38178982576, -70058807427, 29841351059, -2041586368, -76845221229, -108708911846, -8810978963, -40693152795, 40694651626, 108742774194, 2042119468, 70059287150, 2516372627, 70533541606, -36153441907, 31881099349;
  -38097864583, -70079509310, -76829673497, -108795161724, 29943198438, -2041554331, -8774592478, -40758583426, 40760118530, 2042119468, 108829044828, 70079972989, 2662958198, -36072433262, 70700808173, 31982903830;
  -67714925763, -108321701431, -29457514336, -70078172197, -29436805236, -70057476886, 8811852943, -31811861190, 31812470156, 70059287150, 70079972989, 108354248371, -35905370459, 2357089139, 2377765061, 40623389029;
  67451836249, 35899737822, 28900828515, -2662535375, 29047405458, -2515947811, -9504079241, -41066624122, 41067980440, 2516372627, 2662958198, -35905370459, 108548433342, 69966438083, 70113030338, 31561526458;
  37846385237, -2356136269, 76259101696, 36066271566, -30332583791, -70531871657, 8082382194, -32119901518, 32120331734, 70533541606, -36072433262, 2357089139, 69966438083, 108407793248, 1790001290, 40202027329;
  37927512676, -2376828235, -30398018101, -70699117667, 76441942828, 36147312389, 8118770974, -32185329434, 32185795872, -36153441907, 70700808173, 2377765061, 70113030338, 1790001290, 108656074702, 40303831361;
  8319542500, -40620950016, 16960766147, -31980628507, 17062579489, -31878814420, 25702599590, -23247927483, 23227750419, 31881099349, 31982903830, 40623389029, 31561526458, 40202027329, 40303831361, 48953401956]

def expanded : Matrix (Fin 24) (Fin 24) ℤ :=
  !![15848396, -10799101, -836809, -1123585, -849485, -1136261, -50090, -374251, -780795, -1067660, 18574, -305624, 5927, -318329, -10147802, 2825711, -10749889, -1074483, -1087118, -325104, -1018423, -256383, -269047, 2874883;
  -10799101, 48961498618, -8638715188, 40302890132, -8740551625, 40201052055, -17382207597, 31559786263, -8319054451, 40622492342, -16960694689, 31981210816, -17062531655, 31879373268, -25697491817, 23227808857, -23242408599, -31881523697, -31983351816, -40623672891, -31561864353, -40202201162, -40304028752, -48936099775;
  -836809, -8638715188, 76998362469, 68326180535, -29776004389, -38412386148, 47193510413, 38553642992, -29609582627, -38245962593, 47359930581, 38720068141, -59402833831, -68030100988, 17585556820, 8945603362, -8945168014, 68019586471, -38718783315, 38247140049, -38552399189, 38413525769, -68336446463, 8639116649;
  -1123585, 40302890132, 68326180535, 108657825249, -38514219768, 1789475710, 29812649130, 70113273023, -37926341414, 2377298744, 30400541538, 70701082003, -76453533238, -36153593063, -8112598991, 32187711927, -32188043971, 36147816666, -70700475630, -2376864169, -70112644597, -1789047190, -108623665013, -40301434503;
  -849485, -8740551625, -29776004389, -38514219768, 76953722333, 68179711150, 47148776583, 38407088092, -29528469601, -38266677831, -59321819568, -68050896672, 47396311847, 38654629553, 17621948690, 8880169663, -8879698095, -38653314604, 68040404695, 38267839232, -38405815562, -68189976808, 38515337798, 8740929542;
  -1136261, 40201052055, -38412386148, 1789475710, 68179711150, 108409523328, 29767919676, 69966720852, -37845232779, 2356577483, -76270689276, -36072559970, 30335088701, 70533806969, -8076207134, 32122276572, -32122572399, -70533180025, 36066815688, -2356158941, -69966063717, -108375373323, -1789058289, -40199619967;
  -50090, -17382207597, 47193510413, 29812649130, 47148776583, 29767919676, 94376128651, 76959126539, -59154647080, -76524975678, -11941198610, -29319865217, -11985925278, -29364601833, 35210054535, 17827835584, -17827746758, 29367020328, 29322276160, 76513434875, -76970489898, -29765427585, -29810178915, 17382168861;
  -374251, 31559786263, 38553642992, 70113273023, 38407088092, 69966720852, 76959126539, 108547477194, -67462368446, -35905459444, -28898498877, 2663465776, -29045047086, 2516906914, 9510211976, 41069151855, -41069249737, -2515960263, -2662517105, 35899186077, -108514670312, -69964798252, -70111361785, -31559314130;
  -780795, -8319054451, -29609582627, -37926341414, -29528469601, -37845232779, -59154647080, -67462368446, 76057114340, 67704564589, 46419326693, 38099039090, 46500430273, 38180157171, 16892410972, 8572087677, -8571794931, -38178982576, -38097864583, -67714925763, 67451836249, 37846385237, 37927512676, 8319542500;
  -1067660, 40622492342, -38245962593, 2377298744, -38266677831, 2356577483, -76524975678, -35905459444, 67704564589, 108355724219, 29459948712, 70080005322, 29439223557, 70059293978, -8805726676, 31814155680, -31814630346, -70058807427, -70079509310, -108321701431, 35899737822, -2356136269, -2376828235, -40620950016;
  18574, -16960694689, 47359930581, 30400541538, -59321819568, -76270689276, -11941198610, -28898498877, 46419326693, 29459948712, 93813833631, 76818253131, -12881821277, -29839072924, 34480500803, 17519753230, -17519843262, 29841351059, -76829673497, -29457514336, 28900828515, 76259101696, -30398018101, 16960766147;
  -305624, 31981210816, 38720068141, 70701082003, -68050896672, -36072559970, -29319865217, 2663465776, 38099039090, 70080005322, 76818253131, 108827848482, -29940897805, 2042392632, 8780708448, 40761031331, -40761308016, -2041586368, -108795161724, -70078172197, -2662535375, 36066271566, -70699117667, -31980628507;
  5927, -17062531655, -59402833831, -76453533238, 47396311847, 30335088701, -11985925278, -29045047086, 46500430273, 29439223557, -12881821277, -29940897805, 93931217449, 76833831086, 34516890378, 17454316816, -17454370577, -76845221229, 29943198438, -29436805236, 29047405458, -30332583791, 76441942828, 17062579489;
  -318329, 31879373268, -68030100988, -36153593063, 38654629553, 70533806969, -29364601833, 2516906914, 38180157171, 70059293978, -29839072924, 2042392632, 76833831086, 108741619195, 8817102600, 40695598691, -40695839210, -108708911846, -2041554331, -70057476886, -2515947811, -70531871657, 36147312389, -31878814420;
  -10147802, -25697491817, 17585556820, -8112598991, 17621948690, -8076207134, 35210054535, 9510211976, 16892410972, -8805726676, 34480500803, 8780708448, 34516890378, 8817102600, 52113668909, 26400921517, -26395881488, -8810978963, -8774592478, 8811852943, -9504079241, 8082382194, 8118770974, 25702599590;
  2825711, 23227808857, 8945603362, 32187711927, 8880169663, 32122276572, 17827835584, 41069151855, 8572087677, 31814155680, 17519753230, 40761031331, 17454316816, 40695598691, 26400921517, 49651674711, -49634381796, -40693152795, -40758583426, -31811861190, -41066624122, -32119901518, -32185329434, -23247927483;
  -10749889, -23242408599, -8945168014, -32188043971, -8879698095, -32122572399, -17827746758, -41069249737, -8571794931, -31814630346, -17519843262, -40761308016, -17454370577, -40695839210, -26395881488, -49634381796, 49659789865, 40694651626, 40760118530, 31812470156, 41067980440, 32120331734, 32185795872, 23227750419;
  -1074483, -31881523697, 68019586471, 36147816666, -38653314604, -70533180025, 29367020328, -2515960263, -38178982576, -70058807427, 29841351059, -2041586368, -76845221229, -108708911846, -8810978963, -40693152795, 40694651626, 108742774194, 2042119468, 70059287150, 2516372627, 70533541606, -36153441907, 31881099349;
  -1087118, -31983351816, -38718783315, -70700475630, 68040404695, 36066815688, 29322276160, -2662517105, -38097864583, -70079509310, -76829673497, -108795161724, 29943198438, -2041554331, -8774592478, -40758583426, 40760118530, 2042119468, 108829044828, 70079972989, 2662958198, -36072433262, 70700808173, 31982903830;
  -325104, -40623672891, 38247140049, -2376864169, 38267839232, -2356158941, 76513434875, 35899186077, -67714925763, -108321701431, -29457514336, -70078172197, -29436805236, -70057476886, 8811852943, -31811861190, 31812470156, 70059287150, 70079972989, 108354248371, -35905370459, 2357089139, 2377765061, 40623389029;
  -1018423, -31561864353, -38552399189, -70112644597, -38405815562, -69966063717, -76970489898, -108514670312, 67451836249, 35899737822, 28900828515, -2662535375, 29047405458, -2515947811, -9504079241, -41066624122, 41067980440, 2516372627, 2662958198, -35905370459, 108548433342, 69966438083, 70113030338, 31561526458;
  -256383, -40202201162, 38413525769, -1789047190, -68189976808, -108375373323, -29765427585, -69964798252, 37846385237, -2356136269, 76259101696, 36066271566, -30332583791, -70531871657, 8082382194, -32119901518, 32120331734, 70533541606, -36072433262, 2357089139, 69966438083, 108407793248, 1790001290, 40202027329;
  -269047, -40304028752, -68336446463, -108623665013, 38515337798, -1789058289, -29810178915, -70111361785, 37927512676, -2376828235, -30398018101, -70699117667, 76441942828, 36147312389, 8118770974, -32185329434, 32185795872, -36153441907, 70700808173, 2377765061, 70113030338, 1790001290, 108656074702, 40303831361;
  2874883, -48936099775, 8639116649, -40301434503, 8740929542, -40199619967, 17382168861, -31559314130, 8319542500, -40620950016, 16960766147, -31980628507, 17062579489, -31878814420, 25702599590, -23247927483, 23227750419, 31881099349, 31982903830, 40623389029, 31561526458, 40202027329, 40303831361, 48953401956]

theorem basisRow00 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow17 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 17 j = ((basisInt 17 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow18 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 18 j = ((basisInt 18 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow19 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 19 j = ((basisInt 19 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow20 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 20 j = ((basisInt 20 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow21 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 21 j = ((basisInt 21 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow22 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 22 j = ((basisInt 22 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow23 : ∀ j : Fin 16,
    Flag7Data.Block04.basis 23 j = ((basisInt 23 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block04.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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
  · exact basisRow15 j
  · exact basisRow16 j
  · exact basisRow17 j
  · exact basisRow18 j
  · exact basisRow19 j
  · exact basisRow20 j
  · exact basisRow21 j
  · exact basisRow22 j
  · exact basisRow23 j

theorem productRow00 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 16 j = intermediate 16 j := by decide +kernel
theorem productRow17 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 17 j = intermediate 17 j := by decide +kernel
theorem productRow18 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 18 j = intermediate 18 j := by decide +kernel
theorem productRow19 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 19 j = intermediate 19 j := by decide +kernel
theorem productRow20 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 20 j = intermediate 20 j := by decide +kernel
theorem productRow21 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 21 j = intermediate 21 j := by decide +kernel
theorem productRow22 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 22 j = intermediate 22 j := by decide +kernel
theorem productRow23 : ∀ j : Fin 16,
    (basisInt * Flag7Data.Block04.numerator) 23 j = intermediate 23 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block04.numerator = intermediate := by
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
  · exact productRow15 j
  · exact productRow16 j
  · exact productRow17 j
  · exact productRow18 j
  · exact productRow19 j
  · exact productRow20 j
  · exact productRow21 j
  · exact productRow22 j
  · exact productRow23 j

theorem expansionRow00 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel
theorem expansionRow16 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 16 j = expanded 16 j := by decide +kernel
theorem expansionRow17 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 17 j = expanded 17 j := by decide +kernel
theorem expansionRow18 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 18 j = expanded 18 j := by decide +kernel
theorem expansionRow19 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 19 j = expanded 19 j := by decide +kernel
theorem expansionRow20 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 20 j = expanded 20 j := by decide +kernel
theorem expansionRow21 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 21 j = expanded 21 j := by decide +kernel
theorem expansionRow22 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 22 j = expanded 22 j := by decide +kernel
theorem expansionRow23 : ∀ j : Fin 24,
    (intermediate * basisIntᵀ) 23 j = expanded 23 j := by decide +kernel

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
  · exact expansionRow15 j
  · exact expansionRow16 j
  · exact expansionRow17 j
  · exact expansionRow18 j
  · exact expansionRow19 j
  · exact expansionRow20 j
  · exact expansionRow21 j
  · exact expansionRow22 j
  · exact expansionRow23 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block04.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block04.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block04.numerator expanded Flag7Data.Block04.basis
    Flag7Data.Block04.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block04
