import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block08

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 9

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block09
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 16) (Fin 15) ℤ :=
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

def intermediate : Matrix (Fin 16) (Fin 15) ℤ :=
  !![-1164213824586, -347757768464, -25178502603, -1683022866938, 363606791229, 563772577600, 486500671687, -313228329278, -480265119902, 610758767648, 1409049842724, -1216380319164, 307476411185, -49650608031, 465288459122;
  1683771439383, 376415999554, 129477174103, 1835696107719, -192931724452, -1063019675513, -305592466251, 230919786137, 404183342927, -303640099881, -1776100246254, 1185753917398, -481343184896, 8250663613, -821093257199;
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

def expanded : Matrix (Fin 16) (Fin 16) ℤ :=
  !![1036276306988, -1164213824586, -347757768464, -25178502603, -1683022866938, 363606791229, 563772577600, 486500671687, -313228329278, -480265119902, 610758767648, 1409049842724, -1216380319164, 307476411185, -49650608031, 465288459122;
  -1164213824586, 1683771439383, 376415999554, 129477174103, 1835696107719, -192931724452, -1063019675513, -305592466251, 230919786137, 404183342927, -303640099881, -1776100246254, 1185753917398, -481343184896, 8250663613, -821093257199;
  -347757768464, 376415999554, 1957721217389, -441158252793, 529861316094, -1071516402808, -2685443052562, 1092069566010, -1560486675780, 336673155557, 2257810731667, -330567744180, 278837076896, 636163191488, 502349358698, -1444931175018;
  -25178502603, 129477174103, -441158252793, 497417288165, -53836087758, 331773366465, 1077488292789, -256304057879, 476467430022, 30820945123, -1123117088660, -111574095016, 7114243434, -462265722183, -402072929594, 136908156103;
  -1683022866938, 1835696107719, 529861316094, -53836087758, 2878044792710, -502772150991, -850534803112, -736003475722, 445650072944, 682098056736, -931740033258, -2241214254181, 1982781019179, -344820106262, 31676950194, -664806622168;
  363606791229, -192931724452, -1071516402808, 331773366465, -502772150991, 855102950735, 1424405220532, -223721372480, 599683699302, -408476926822, -909192519605, 340277505233, -486754347536, -292377254925, -446864583243, 643659418172;
  563772577600, -1063019675513, -2685443052562, 1077488292789, -850534803112, 1424405220532, 5454040765946, -1645968185489, 2238058897961, -349222114493, -4469850820210, 740887932728, -203703612330, -906514869943, -1185931711262, 2226324348021;
  486500671687, -305592466251, 1092069566010, -256304057879, -736003475722, -223721372480, -1645968185489, 1366738463121, -1461946495461, -284959478834, 2255644012529, 656237266911, -806797384591, 652246428704, 167307843350, -865810783772;
  -313228329278, 230919786137, -1560486675780, 476467430022, 445650072944, 599683699302, 2238058897961, -1461946495461, 1917997429934, 302870400183, -2662874968160, -329942547072, 391738957653, -1022836049612, -390313701306, 1112473030998;
  -480265119902, 404183342927, 336673155557, 30820945123, 682098056736, -408476926822, -349222114493, -284959478834, 302870400183, 555966124506, -298399091562, -414516978141, 458323796740, -333017335262, 103404719597, -251288167838;
  610758767648, -303640099881, 2257810731667, -1123117088660, -931740033258, -909192519605, -4469850820210, 2255644012529, -2662874968160, -298399091562, 5237462156027, 876643494372, -1146133216323, 1380746074152, 1018998824790, -1633485316125;
  1409049842724, -1776100246254, -330567744180, -111574095016, -2241214254181, 340277505233, 740887932728, 656237266911, -329942547072, -414516978141, 876643494372, 2206022389206, -1754020990022, 381881898507, -35026013126, 688878913232;
  -1216380319164, 1185753917398, 278837076896, 7114243434, 1982781019179, -486754347536, -203703612330, -806797384591, 391738957653, 458323796740, -1146133216323, -1754020990022, 1709972890836, -188753658949, 72492229454, -304758362949;
  307476411185, -481343184896, 636163191488, -462265722183, -344820106262, -292377254925, -906514869943, 652246428704, -1022836049612, -333017335262, 1380746074152, 381881898507, -188753658949, 836373261780, 285681107605, -215566925292;
  -49650608031, 8250663613, 502349358698, -402072929594, 31676950194, -446864583243, -1185931711262, 167307843350, -390313701306, 103404719597, 1018998824790, -35026013126, 72492229454, 285681107605, 455154475930, -260858257169;
  465288459122, -821093257199, -1444931175018, 136908156103, -664806622168, 643659418172, 2226324348021, -865810783772, 1112473030998, -251288167838, -1633485316125, 688878913232, -304758362949, -215566925292, -260858257169, 1384985747535]

theorem basisRow00 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 15,
    Flag7Data.Block09.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block09.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 15,
    (basisInt * Flag7Data.Block09.numerator) 15 j = intermediate 15 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block09.numerator = intermediate := by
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

theorem expansionRow00 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 16,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel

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

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block09.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block09.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block09.numerator expanded Flag7Data.Block09.basis
    Flag7Data.Block09.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block09
