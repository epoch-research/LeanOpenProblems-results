import Submission.Flag7PSD
import Submission.Flag7Data.Block08

set_option Elab.async false

/-!
# Exact certificate block 9

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 76; 16 flags, rank dimension 15.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block09
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1683771439383, 376415999554, 129477174103, 1835696107719, -192931724452, -1063019675513, -305592466251, 230919786137, 404183342927, -303640099881, -1776100246254, 1185753917398, -481343184896, 8250663613, -821093257199;
  376415999554, 1957721217389, -441158252793, 529861316094, -1071516402808, -2685443052562, 1092069566010, -1560486675780, 336673155557, 2257810731667, -330567744180, 278837076896, 636163191488, 502349358698, -1444931175018;
  129477174103, -441158252793, 497417288165, -53836087758, 331773366465, 1077488292789, -256304057879, 476467430022, 30820945123, -1123117088660, -111574095016, 7114243434, -462265722183, -402072929594, 136908156103;
  1835696107719, 529861316094, -53836087758, 2878044792710, -502772150991, -850534803112, -736003475722, 445650072944, 682098056736, -931740033258, -2241214254181, 1982781019179, -344820106262, 31676950194, -664806622168;
  -192931724452, -1071516402808, 331773366465, -502772150991, 855102950735, 1424405220532, -223721372480, 599683699302, -408476926822, -909192519605, 340277505233, -486754347536, -292377254925, -446864583243, 643659418172;
  -1063019675513, -2685443052562, 1077488292789, -850534803112, 1424405220532, 5454040765946, -1645968185489, 2238058897961, -349222114493, -4469850820210, 740887932728, -203703612330, -906514869943, -1185931711262, 2226324348021;
  -305592466251, 1092069566010, -256304057879, -736003475722, -223721372480, -1645968185489, 1366738463121, -1461946495461, -284959478834, 2255644012529, 656237266911, -806797384591, 652246428704, 167307843350, -865810783772;
  230919786137, -1560486675780, 476467430022, 445650072944, 599683699302, 2238058897961, -1461946495461, 1917997429934, 302870400183, -2662874968160, -329942547072, 391738957653, -1022836049612, -390313701306, 1112473030998;
  404183342927, 336673155557, 30820945123, 682098056736, -408476926822, -349222114493, -284959478834, 302870400183, 555966124506, -298399091562, -414516978141, 458323796740, -333017335262, 103404719597, -251288167838;
  -303640099881, 2257810731667, -1123117088660, -931740033258, -909192519605, -4469850820210, 2255644012529, -2662874968160, -298399091562, 5237462156027, 876643494372, -1146133216323, 1380746074152, 1018998824790, -1633485316125;
  -1776100246254, -330567744180, -111574095016, -2241214254181, 340277505233, 740887932728, 656237266911, -329942547072, -414516978141, 876643494372, 2206022389206, -1754020990022, 381881898507, -35026013126, 688878913232;
  1185753917398, 278837076896, 7114243434, 1982781019179, -486754347536, -203703612330, -806797384591, 391738957653, 458323796740, -1146133216323, -1754020990022, 1709972890836, -188753658949, 72492229454, -304758362949;
  -481343184896, 636163191488, -462265722183, -344820106262, -292377254925, -906514869943, 652246428704, -1022836049612, -333017335262, 1380746074152, 381881898507, -188753658949, 836373261780, 285681107605, -215566925292;
  8250663613, 502349358698, -402072929594, 31676950194, -446864583243, -1185931711262, 167307843350, -390313701306, 103404719597, 1018998824790, -35026013126, 72492229454, 285681107605, 455154475930, -260858257169;
  -821093257199, -1444931175018, 136908156103, -664806622168, 643659418172, 2226324348021, -865810783772, 1112473030998, -251288167838, -1633485316125, 688878913232, -304758362949, -215566925292, -260858257169, 1384985747535]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 15) (Fin 15) ℤ :=
  !![243702, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -51648, 231028, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -69184, 130531, 520223, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -402570, 17120, 158348, 354574, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -170887, 350846, -94392, 165191, 701533, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  1254252, 737521, -1527748, -720210, 19771, 814452, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  543980, -31130715, 6129104, 6410002, -31425347, 242843, 24748753, 0, 0, 0, 0, 0, 0, 0, 0;
  808131, 1280601, -1413251, -580440, 472606, 575858, 346564, 930992, 0, 0, 0, 0, 0, 0, 0;
  1193014, -22661387, -1093045, 155784, 7527800, -42586, -7631840, -31432491, 31446447, 0, 0, 0, 0, 0, 0;
  -2098730, -1200953, 4095591, 1708081, -1402578, -666577, -585776, 618994, -1478010, 1263698, 0, 0, 0, 0, 0;
  17305689, 3847021, 7246724, 3703126, -9274357, 31319, -15316675, -4252674, -16643779, -32085, 20866089, 0, 0, 0, 0;
  23453065, 7108272, -4691432, -12008374, 10038437, -323749, 4252978, 6539093, -4583957, -151653, 31233329, 33015601, 0, 0, 0;
  21995266, 9391030, 10345533, -14725730, 8833678, -146159, 7033780, 26677293, 13173819, -124993, 8422875, 9275459, 38933821, 0, 0;
  27153212, 33728761, 42157916, -5724564, 41839998, 247484, -555206, 30499705, -4645906, 159601, 39591733, 30740037, 34941239, 44925784, 0;
  6499578, 7648112, 310872, -2912811, -2326502, 15306, 18584671, -12046345, 5169860, 115130, -8652749, 2692593, -18072470, 2142801, 36317015]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 16) (Fin 15) ℚ :=
  !![-1, -1, -1, 0, -1, 0, 0, -1, 0, 0, -1, -1, -1, -1, 0;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 15, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 15, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 15, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 15, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 15, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 15, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 15, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 15, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 15, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 15, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 15, numerator 10 j = numerator j 10 := by
  decide +kernel

theorem symmetric_row11 : ∀ j : Fin 15, numerator 11 j = numerator j 11 := by
  decide +kernel

theorem symmetric_row12 : ∀ j : Fin 15, numerator 12 j = numerator j 12 := by
  decide +kernel

theorem symmetric_row13 : ∀ j : Fin 15, numerator 13 j = numerator j 13 := by
  decide +kernel

theorem symmetric_row14 : ∀ j : Fin 15, numerator 14 j = numerator j 14 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 15), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 15), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 15), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 15), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 15), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 15), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 15), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 15), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 15), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 15), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 15), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 11. -/
theorem row11 :
    (∑ j ∈ Finset.univ.erase (11 : Fin 15), |(congruence * numerator * congruenceᵀ) 11 j|) <
      (congruence * numerator * congruenceᵀ) 11 11 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 12. -/
theorem row12 :
    (∑ j ∈ Finset.univ.erase (12 : Fin 15), |(congruence * numerator * congruenceᵀ) 12 j|) <
      (congruence * numerator * congruenceᵀ) 12 12 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 13. -/
theorem row13 :
    (∑ j ∈ Finset.univ.erase (13 : Fin 15), |(congruence * numerator * congruenceᵀ) 13 j|) <
      (congruence * numerator * congruenceᵀ) 13 13 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 14. -/
theorem row14 :
    (∑ j ∈ Finset.univ.erase (14 : Fin 15), |(congruence * numerator * congruenceᵀ) 14 j|) <
      (congruence * numerator * congruenceᵀ) 14 14 := by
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

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 16) (Fin 16) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 16 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 16 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block09
