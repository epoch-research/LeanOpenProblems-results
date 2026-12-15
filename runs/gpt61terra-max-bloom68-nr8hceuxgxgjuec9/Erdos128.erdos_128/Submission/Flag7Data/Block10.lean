import Submission.Flag7PSD
import Submission.Flag7Data.Block09

set_option Elab.async false

/-!
# Exact certificate block 10

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 324; 15 flags, rank dimension 14.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block10
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 14) (Fin 14) ℤ :=
  !![307006170222, -120169175126, -352512958518, -122484811371, -353978020711, -22508778089, 275720328763, -174094487702, 598029948254, 588921126029, -335336914929, -13470757705, 187417097566, -183198367181;
  -120169175126, 514493274412, -41372479216, 111464005561, -454586622605, 15422039875, 116655952124, -124871830656, -57435510754, -440458215948, 111502509552, -60811911191, -29274685025, -33022481741;
  -352512958518, -41372479216, 2022707106025, -455655152374, 1559905069531, 80798311038, -678460273476, 596412080875, -898830730417, -1289396062228, 595072492564, -3847756509, -384519882449, 284693589946;
  -122484811371, 111464005561, -455655152374, 521329068068, -46144315822, 12032878125, 115405458948, -129429737567, -477248279300, -70786073235, 109295722754, -57251938784, -24051797044, -30947861978;
  -353978020711, -454586622605, 1559905069531, -46144315822, 2040552769740, 85536062820, -680888899786, 598744538191, -1285883160177, -911530133872, 598124998809, -3084202738, -387976015722, 283909439705;
  -22508778089, 15422039875, 80798311038, 12032878125, 85536062820, 107766839995, 14584668046, -15403885793, 76975172556, 67753336895, 23279769453, 21879689584, -47774020143, -42505574087;
  275720328763, 116655952124, -678460273476, 115405458948, -680888899786, 14584668046, 450083947408, -337681918320, 582964707074, 578726421636, -332656869078, -51150758084, 203851738980, -265070165323;
  -174094487702, -124871830656, 596412080875, -129429737567, 598744538191, -15403885793, -337681918320, 312525941533, -343895759838, -353237630829, 279562338098, -14280953608, -189608654324, 185712272877;
  598029948254, -57435510754, -898830730417, -477248279300, -1285883160177, 76975172556, 582964707074, -343895759838, 2108342810817, 1614322349679, -687473418278, 5478921944, 286308989528, -374288070027;
  588921126029, -440458215948, -1289396062228, -70786073235, -911530133872, 67753336895, 578726421636, -353237630829, 1614322349679, 1994980758509, -688920287893, 12656677955, 296433667608, -367016254612;
  -335336914929, 111502509552, 595072492564, 109295722754, 598124998809, 23279769453, -332656869078, 279562338098, -687473418278, -688920287893, 453579997710, -53038227047, -270588060523, 198618711429;
  -13470757705, -60811911191, -3847756509, -57251938784, -3084202738, 21879689584, -51150758084, -14280953608, 5478921944, 12656677955, -53038227047, 84792835744, 29675039199, 29395024751;
  187417097566, -29274685025, -384519882449, -24051797044, -387976015722, -47774020143, 203851738980, -189608654324, 286308989528, 296433667608, -270588060523, 29675039199, 186234875495, -107963850689;
  -183198367181, -33022481741, 284693589946, -30947861978, 283909439705, -42505574087, -265070165323, 185712272877, -374288070027, -367016254612, 198618711429, 29395024751, -107963850689, 180510656365]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 14) (Fin 14) ℤ :=
  !![570724, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  181040, 462519, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  329889, 97482, 254072, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  519087, 3627, 232255, 629091, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  102160, 996282, -906624, -896154, 963346, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -68282, -142482, 32281, 9877, -109871, 997906, 0, 0, 0, 0, 0, 0, 0, 0;
  -25330281, -8211824, 725522, -8255511, 780612, -7373300, 22285920, 0, 0, 0, 0, 0, 0, 0;
  -2211995, -727071, 44551, -555401, -105273, -399934, 2754164, 1529308, 0, 0, 0, 0, 0, 0;
  12644648, 4215079, 363328, 5845951, -25928, 1689294, -13369935, -2470682, 1260359, 0, 0, 0, 0, 0;
  11545594, 5528190, -121439, 3514993, 345699, 1733994, -11972684, -1969190, -265128, 1334161, 0, 0, 0, 0;
  -6890666, -14446096, -426507, -14499349, -442113, -9656611, 8726387, -31384276, 255015, 317480, 30208435, 0, 0, 0;
  31993485, 5973893, 62081, 5983288, 62395, -18270921, 38391675, 32096404, 68182, 63938, 38357011, 70687091, 0, 0;
  -29493139, 1387468, -400075, 1436678, -386238, 21801623, 42560175, 65696738, 547124, 500026, 10805253, 11718937, 66549848, 0;
  54647959, -303998, 392796, -336583, 384891, 44002979, 42131200, 2406630, -141632, -107871, 59446478, 14316958, 47266222, 83898760]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 15) (Fin 14) ℚ :=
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

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 14, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 14, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 14, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 14, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 14, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 14, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 14, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 14, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 14, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 14, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 14, numerator 10 j = numerator j 10 := by
  decide +kernel

theorem symmetric_row11 : ∀ j : Fin 14, numerator 11 j = numerator j 11 := by
  decide +kernel

theorem symmetric_row12 : ∀ j : Fin 14, numerator 12 j = numerator j 12 := by
  decide +kernel

theorem symmetric_row13 : ∀ j : Fin 14, numerator 13 j = numerator j 13 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 14), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 14), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 14), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 14), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 14), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 14), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 14), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 14), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 14), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 14), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 14), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 11. -/
theorem row11 :
    (∑ j ∈ Finset.univ.erase (11 : Fin 14), |(congruence * numerator * congruenceᵀ) 11 j|) <
      (congruence * numerator * congruenceᵀ) 11 11 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 12. -/
theorem row12 :
    (∑ j ∈ Finset.univ.erase (12 : Fin 14), |(congruence * numerator * congruenceᵀ) 12 j|) <
      (congruence * numerator * congruenceᵀ) 12 12 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 13. -/
theorem row13 :
    (∑ j ∈ Finset.univ.erase (13 : Fin 14), |(congruence * numerator * congruenceᵀ) 13 j|) <
      (congruence * numerator * congruenceᵀ) 13 13 := by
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

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 15) (Fin 15) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 15 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 15 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block10
