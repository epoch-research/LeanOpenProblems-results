import Submission.Flag7PSD
import Submission.Flag7Data.Block03

set_option Elab.async false

/-!
# Exact certificate block 4

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 8; 24 flags, rank dimension 16.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block04
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 16) (Fin 16) ℤ :=
  !![76057114340, 67704564589, 46419326693, 38099039090, 46500430273, 38180157171, 16892410972, 8572087677, -8571794931, -38178982576, -38097864583, -67714925763, 67451836249, 37846385237, 37927512676, 8319542500;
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

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1146648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -1283710, 1442078, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -1049277, 311877, 1264333, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  27878694, -27905140, -27916131, 27947694, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -1390753, -393059, 114302, 1151611, 1789390, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  16168480, -16226590, 15947367, -15910253, -32125355, 32179763, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  13364781, 27731360, -27251051, -13859043, -27251026, -13859101, 41160042, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  24450183, -3633526, 4133829, -24963295, 4133758, -24963212, -32732116, 53590930, 0, 0, 0, 0, 0, 0, 0, 0;
  -11862164, -1238054, 1457039, 11649920, 1456973, 11649967, 8951243, 30535003, 52610437, 0, 0, 0, 0, 0, 0, 0;
  1987744, 9789501, -10051221, -1724083, 27548572, 14002815, -19482508, 19203687, -12055271, 53333369, 0, 0, 0, 0, 0, 0;
  1872950, 9224334, 28195393, 14130090, -11708226, -2560270, -18357692, 18094931, -11359319, -3173402, 53427623, 0, 0, 0, 0, 0;
  26865368, 11396670, -1930235, 9274275, -1930212, 9274286, -23004412, 6121884, 326271, -9865554, -9865564, 55476426, 0, 0, 0, 0;
  -4462579, -21080197, -17567557, 5213465, -17567568, 5213514, -16395225, 43271713, -28742509, -12736787, -12736843, 30839672, 56006813, 0, 0, 0;
  -20799327, 17880968, 9723512, -25947647, -6982847, 6201263, -11545399, 20626183, -11733467, -9574655, 44327505, -33863249, -39734757, 69345756, 0, 0;
  -14516823, 12479969, -11011795, 16140096, 12924652, -29922016, -8058078, 14395969, -8189324, 50742649, -26487012, -23634732, -27732749, -25478603, 73878234, 0;
  -20561084, 26532515, -23575068, 22948349, -23575063, 22948364, -81841460, 122830883, 161799882, -38068981, -38069016, -39962956, -40641885, -42731444, -42731444, 275673277]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 24) (Fin 16) ℚ :=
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

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 16, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 16, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 16, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 16, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 16, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 16, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 16, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 16, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 16, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 16, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 16, numerator 10 j = numerator j 10 := by
  decide +kernel

theorem symmetric_row11 : ∀ j : Fin 16, numerator 11 j = numerator j 11 := by
  decide +kernel

theorem symmetric_row12 : ∀ j : Fin 16, numerator 12 j = numerator j 12 := by
  decide +kernel

theorem symmetric_row13 : ∀ j : Fin 16, numerator 13 j = numerator j 13 := by
  decide +kernel

theorem symmetric_row14 : ∀ j : Fin 16, numerator 14 j = numerator j 14 := by
  decide +kernel

theorem symmetric_row15 : ∀ j : Fin 16, numerator 15 j = numerator j 15 := by
  decide +kernel

/-- Exact symmetry of the integer numerator. -/
theorem numerator_symmetric : ∀ i j, numerator i j = numerator j i := by
  intro i
  fin_cases i
  · exact symmetric_row00
  · exact symmetric_row01
  · exact symmetric_row02
  · exact symmetric_row03
  · exact symmetric_row04
  · exact symmetric_row05
  · exact symmetric_row06
  · exact symmetric_row07
  · exact symmetric_row08
  · exact symmetric_row09
  · exact symmetric_row10
  · exact symmetric_row11
  · exact symmetric_row12
  · exact symmetric_row13
  · exact symmetric_row14
  · exact symmetric_row15

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 16), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 16), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 16), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 16), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 16), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 16), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 16), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 16), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 16), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 16), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 16), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 11. -/
theorem row11 :
    (∑ j ∈ Finset.univ.erase (11 : Fin 16), |(congruence * numerator * congruenceᵀ) 11 j|) <
      (congruence * numerator * congruenceᵀ) 11 11 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 12. -/
theorem row12 :
    (∑ j ∈ Finset.univ.erase (12 : Fin 16), |(congruence * numerator * congruenceᵀ) 12 j|) <
      (congruence * numerator * congruenceᵀ) 12 12 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 13. -/
theorem row13 :
    (∑ j ∈ Finset.univ.erase (13 : Fin 16), |(congruence * numerator * congruenceᵀ) 13 j|) <
      (congruence * numerator * congruenceᵀ) 13 13 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 14. -/
theorem row14 :
    (∑ j ∈ Finset.univ.erase (14 : Fin 16), |(congruence * numerator * congruenceᵀ) 14 j|) <
      (congruence * numerator * congruenceᵀ) 14 14 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 15. -/
theorem row15 :
    (∑ j ∈ Finset.univ.erase (15 : Fin 16), |(congruence * numerator * congruenceᵀ) 15 j|) <
      (congruence * numerator * congruenceᵀ) 15 15 := by
  decide +kernel

/-- All rows of the exact integer congruence are strictly dominant. -/
theorem dominance : ∀ i, (∑ j ∈ Finset.univ.erase i, |(congruence * numerator * congruenceᵀ) i j|) <
      (congruence * numerator * congruenceᵀ) i i := by
  intro i
  fin_cases i
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 24) (Fin 24) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 24 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 24 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block04
