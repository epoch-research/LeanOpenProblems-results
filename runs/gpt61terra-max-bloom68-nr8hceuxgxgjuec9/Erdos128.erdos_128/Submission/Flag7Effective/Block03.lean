import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block02

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 3

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block03
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 32) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  0, 0, 0, -1;
  0, 0, -1, 0;
  0, 0, -1, -1;
  0, -1, 0, 0;
  0, -1, 0, -1;
  0, -1, -1, 0;
  0, -1, -1, -1;
  -1, 0, 0, 0;
  -1, 0, 0, -1;
  -1, 0, -1, 0;
  -1, 0, -1, -1;
  -1, -1, 0, 0;
  -1, -1, 0, -1;
  -1, -1, -1, 0;
  -1, -1, -1, -1;
  1, 1, 1, 1;
  1, 1, 1, 0;
  1, 1, 0, 1;
  1, 1, 0, 0;
  1, 0, 1, 1;
  1, 0, 1, 0;
  1, 0, 0, 1;
  1, 0, 0, 0;
  0, 1, 1, 1;
  0, 1, 1, 0;
  0, 1, 0, 1;
  0, 1, 0, 0;
  0, 0, 1, 1;
  0, 0, 1, 0;
  0, 0, 0, 1;
  0, 0, 0, 0]

def intermediate : Matrix (Fin 32) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  1071294708, 1078056348, 1058724423, -4281123612;
  1070846803, 1067657822, -4271058143, 1058724423;
  2142141511, 2145714170, -3212333720, -3222399189;
  1071035213, -4288198215, 1067657822, 1078056348;
  2142329921, -3210141867, 2126382245, -3203067264;
  2141882016, -3220540393, -3203400321, 2136780771;
  3213176724, -2142484045, -2144675898, -2144342841;
  -4284112529, 1071035213, 1070846803, 1071294708;
  -3212817821, 2149091561, 2129571226, -3209828904;
  -3213265726, 2138693035, -3200211340, 2130019131;
  -2141971018, 3216749383, -2141486917, -2151104481;
  -3213077316, -3217163002, 2138504625, 2149351056;
  -2141782608, -2139106654, 3197229048, -2131772556;
  -2142230513, -2149505180, -2132553518, 3208075479;
  -1070935805, -1071448832, -1073829095, -1073048133;
  1070935805, 1071448832, 1073829095, 1073048133;
  2142230513, 2149505180, 2132553518, -3208075479;
  2141782608, 2139106654, -3197229048, 2131772556;
  3213077316, 3217163002, -2138504625, -2149351056;
  2141971018, -3216749383, 2141486917, 2151104481;
  3213265726, -2138693035, 3200211340, -2130019131;
  3212817821, -2149091561, -2129571226, 3209828904;
  4284112529, -1071035213, -1070846803, -1071294708;
  -3213176724, 2142484045, 2144675898, 2144342841;
  -2141882016, 3220540393, 3203400321, -2136780771;
  -2142329921, 3210141867, -2126382245, 3203067264;
  -1071035213, 4288198215, -1067657822, -1078056348;
  -2142141511, -2145714170, 3212333720, 3222399189;
  -1070846803, -1067657822, 4271058143, -1058724423;
  -1071294708, -1078056348, -1058724423, 4281123612;
  0, 0, 0, 0]

def expanded : Matrix (Fin 32) (Fin 32) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 4281123612, -1058724423, 3222399189, -1078056348, 3203067264, -2136780771, 2144342841, -1071294708, 3209828904, -2130019131, 2151104481, -2149351056, 2131772556, -3208075479, 1073048133, -1073048133, 3208075479, -2131772556, 2149351056, -2151104481, 2130019131, -3209828904, 1071294708, -2144342841, 2136780771, -3203067264, 1078056348, -3222399189, 1058724423, -4281123612, 0;
  0, -1058724423, 4271058143, 3212333720, -1067657822, -2126382245, 3203400321, 2144675898, -1070846803, -2129571226, 3200211340, 2141486917, -2138504625, -3197229048, 2132553518, 1073829095, -1073829095, -2132553518, 3197229048, 2138504625, -2141486917, -3200211340, 2129571226, 1070846803, -2144675898, -3203400321, 2126382245, 1067657822, -3212333720, -4271058143, 1058724423, 0;
  0, 3222399189, 3212333720, 6434732909, -2145714170, 1076685019, 1066619550, 4289018739, -2142141511, 1080257678, 1070192209, 4292591398, -4287855681, -1065456492, -1075521961, 2146877228, -2146877228, 1075521961, 1065456492, 4287855681, -4292591398, -1070192209, -1080257678, 2142141511, -4289018739, -1066619550, -1076685019, 2145714170, -6434732909, -3212333720, -3222399189, 0;
  0, -1078056348, -1067657822, -2145714170, 4288198215, 3210141867, 3220540393, 2142484045, -1071035213, -2149091561, -2138693035, -3216749383, 3217163002, 2139106654, 2149505180, 1071448832, -1071448832, -2149505180, -2139106654, -3217163002, 3216749383, 2138693035, 2149091561, 1071035213, -2142484045, -3220540393, -3210141867, -4288198215, 2145714170, 1067657822, 1078056348, 0;
  0, 3203067264, -2126382245, 1076685019, 3210141867, 6413209131, 1083759622, 4286826886, -2142329921, 1060737343, -4268712166, -1065644902, 1067811946, 4270879210, -1058570299, 2144496965, -2144496965, 1058570299, -4270879210, -1067811946, 1065644902, 4268712166, -1060737343, 2142329921, -4286826886, -1083759622, -6413209131, -3210141867, -1076685019, 2126382245, -3203067264, 0;
  0, -2136780771, 3203400321, 1066619550, 3220540393, 1083759622, 6423940714, 4287159943, -2141882016, -4278662787, 1061518305, -1075262466, 1078658377, -1058122394, 4282058698, 2145277927, -2145277927, -4282058698, 1058122394, -1078658377, 1075262466, -1061518305, 4278662787, 2141882016, -4287159943, -6423940714, -1083759622, -3220540393, -1066619550, -3203400321, 2136780771, 0;
  0, 2144342841, 2144675898, 4289018739, 2142484045, 4286826886, 4287159943, 6431502784, -3213176724, -1068833883, -1068500826, 1075842015, -1070692679, 1073650162, 1073983219, 3218326060, -3218326060, -1073983219, -1073650162, 1070692679, -1075842015, 1068500826, 1068833883, 3213176724, -6431502784, -4287159943, -4286826886, -2142484045, -4289018739, -2144675898, -2144342841, 0;
  0, -1071294708, -1070846803, -2142141511, -1071035213, -2142329921, -2141882016, -3213176724, 4284112529, 3212817821, 3213265726, 2141971018, 3213077316, 2141782608, 2142230513, 1070935805, -1070935805, -2142230513, -2141782608, -3213077316, -2141971018, -3213265726, -3212817821, -4284112529, 3213176724, 2141882016, 2142329921, 1071035213, 2142141511, 1070846803, 1071294708, 0;
  0, 3209828904, -2129571226, 1080257678, -2149091561, 1060737343, -4278662787, -1068833883, 3212817821, 6422646725, 1083246595, 4293075499, 1063726260, 4273555164, -1065844966, 2143983938, -2143983938, 1065844966, -4273555164, -1063726260, -4293075499, -1083246595, -6422646725, -3212817821, 1068833883, 4278662787, -1060737343, 2149091561, -1080257678, 2129571226, -3209828904, 0;
  0, -2130019131, 3200211340, 1070192209, -2138693035, -4268712166, 1061518305, -1068500826, 3213265726, 1083246595, 6413477066, 4283457935, 1074572691, -1055446440, 4274784031, 2144764900, -2144764900, -4274784031, 1055446440, -1074572691, -4283457935, -6413477066, -1083246595, -3213265726, 1068500826, -1061518305, 4268712166, 2138693035, -1070192209, -3200211340, 2130019131, 0;
  0, 2151104481, 2141486917, 4292591398, -3216749383, -1065644902, -1075262466, 1075842015, 2141971018, 4293075499, 4283457935, 6434562416, -1074778365, 1076326116, 1066708552, 3217813033, -3217813033, -1066708552, -1076326116, 1074778365, -6434562416, -4283457935, -4293075499, -2141971018, -1075842015, 1075262466, 1065644902, 3216749383, -4292591398, -2141486917, -2151104481, 0;
  0, -2149351056, -2138504625, -4287855681, 3217163002, 1067811946, 1078658377, -1070692679, 3213077316, 1063726260, 1074572691, -1074778365, 6430240318, 4280889262, 4291735693, 2142384637, -2142384637, -4291735693, -4280889262, -6430240318, 1074778365, -1074572691, -1063726260, -3213077316, 1070692679, -1078658377, -1067811946, -3217163002, 4287855681, 2138504625, 2149351056, 0;
  0, 2131772556, -3197229048, -1065456492, 2139106654, 4270879210, -1058122394, 1073650162, 2141782608, 4273555164, -1055446440, 1076326116, 4280889262, 6412661818, 1083660214, 3215432770, -3215432770, -1083660214, -6412661818, -4280889262, -1076326116, 1055446440, -4273555164, -2141782608, -1073650162, 1058122394, -4270879210, -2139106654, 1065456492, 3197229048, -2131772556, 0;
  0, -3208075479, 2132553518, -1075521961, 2149505180, -1058570299, 4282058698, 1073983219, 2142230513, -1065844966, 4274784031, 1066708552, 4291735693, 1083660214, 6424289211, 3216213732, -3216213732, -6424289211, -1083660214, -4291735693, -1066708552, -4274784031, 1065844966, -2142230513, -1073983219, -4282058698, 1058570299, -2149505180, 1075521961, -2132553518, 3208075479, 0;
  0, 1073048133, 1073829095, 2146877228, 1071448832, 2144496965, 2145277927, 3218326060, 1070935805, 2143983938, 2144764900, 3217813033, 2142384637, 3215432770, 3216213732, 4289261865, -4289261865, -3216213732, -3215432770, -2142384637, -3217813033, -2144764900, -2143983938, -1070935805, -3218326060, -2145277927, -2144496965, -1071448832, -2146877228, -1073829095, -1073048133, 0;
  0, -1073048133, -1073829095, -2146877228, -1071448832, -2144496965, -2145277927, -3218326060, -1070935805, -2143983938, -2144764900, -3217813033, -2142384637, -3215432770, -3216213732, -4289261865, 4289261865, 3216213732, 3215432770, 2142384637, 3217813033, 2144764900, 2143983938, 1070935805, 3218326060, 2145277927, 2144496965, 1071448832, 2146877228, 1073829095, 1073048133, 0;
  0, 3208075479, -2132553518, 1075521961, -2149505180, 1058570299, -4282058698, -1073983219, -2142230513, 1065844966, -4274784031, -1066708552, -4291735693, -1083660214, -6424289211, -3216213732, 3216213732, 6424289211, 1083660214, 4291735693, 1066708552, 4274784031, -1065844966, 2142230513, 1073983219, 4282058698, -1058570299, 2149505180, -1075521961, 2132553518, -3208075479, 0;
  0, -2131772556, 3197229048, 1065456492, -2139106654, -4270879210, 1058122394, -1073650162, -2141782608, -4273555164, 1055446440, -1076326116, -4280889262, -6412661818, -1083660214, -3215432770, 3215432770, 1083660214, 6412661818, 4280889262, 1076326116, -1055446440, 4273555164, 2141782608, 1073650162, -1058122394, 4270879210, 2139106654, -1065456492, -3197229048, 2131772556, 0;
  0, 2149351056, 2138504625, 4287855681, -3217163002, -1067811946, -1078658377, 1070692679, -3213077316, -1063726260, -1074572691, 1074778365, -6430240318, -4280889262, -4291735693, -2142384637, 2142384637, 4291735693, 4280889262, 6430240318, -1074778365, 1074572691, 1063726260, 3213077316, -1070692679, 1078658377, 1067811946, 3217163002, -4287855681, -2138504625, -2149351056, 0;
  0, -2151104481, -2141486917, -4292591398, 3216749383, 1065644902, 1075262466, -1075842015, -2141971018, -4293075499, -4283457935, -6434562416, 1074778365, -1076326116, -1066708552, -3217813033, 3217813033, 1066708552, 1076326116, -1074778365, 6434562416, 4283457935, 4293075499, 2141971018, 1075842015, -1075262466, -1065644902, -3216749383, 4292591398, 2141486917, 2151104481, 0;
  0, 2130019131, -3200211340, -1070192209, 2138693035, 4268712166, -1061518305, 1068500826, -3213265726, -1083246595, -6413477066, -4283457935, -1074572691, 1055446440, -4274784031, -2144764900, 2144764900, 4274784031, -1055446440, 1074572691, 4283457935, 6413477066, 1083246595, 3213265726, -1068500826, 1061518305, -4268712166, -2138693035, 1070192209, 3200211340, -2130019131, 0;
  0, -3209828904, 2129571226, -1080257678, 2149091561, -1060737343, 4278662787, 1068833883, -3212817821, -6422646725, -1083246595, -4293075499, -1063726260, -4273555164, 1065844966, -2143983938, 2143983938, -1065844966, 4273555164, 1063726260, 4293075499, 1083246595, 6422646725, 3212817821, -1068833883, -4278662787, 1060737343, -2149091561, 1080257678, -2129571226, 3209828904, 0;
  0, 1071294708, 1070846803, 2142141511, 1071035213, 2142329921, 2141882016, 3213176724, -4284112529, -3212817821, -3213265726, -2141971018, -3213077316, -2141782608, -2142230513, -1070935805, 1070935805, 2142230513, 2141782608, 3213077316, 2141971018, 3213265726, 3212817821, 4284112529, -3213176724, -2141882016, -2142329921, -1071035213, -2142141511, -1070846803, -1071294708, 0;
  0, -2144342841, -2144675898, -4289018739, -2142484045, -4286826886, -4287159943, -6431502784, 3213176724, 1068833883, 1068500826, -1075842015, 1070692679, -1073650162, -1073983219, -3218326060, 3218326060, 1073983219, 1073650162, -1070692679, 1075842015, -1068500826, -1068833883, -3213176724, 6431502784, 4287159943, 4286826886, 2142484045, 4289018739, 2144675898, 2144342841, 0;
  0, 2136780771, -3203400321, -1066619550, -3220540393, -1083759622, -6423940714, -4287159943, 2141882016, 4278662787, -1061518305, 1075262466, -1078658377, 1058122394, -4282058698, -2145277927, 2145277927, 4282058698, -1058122394, 1078658377, -1075262466, 1061518305, -4278662787, -2141882016, 4287159943, 6423940714, 1083759622, 3220540393, 1066619550, 3203400321, -2136780771, 0;
  0, -3203067264, 2126382245, -1076685019, -3210141867, -6413209131, -1083759622, -4286826886, 2142329921, -1060737343, 4268712166, 1065644902, -1067811946, -4270879210, 1058570299, -2144496965, 2144496965, -1058570299, 4270879210, 1067811946, -1065644902, -4268712166, 1060737343, -2142329921, 4286826886, 1083759622, 6413209131, 3210141867, 1076685019, -2126382245, 3203067264, 0;
  0, 1078056348, 1067657822, 2145714170, -4288198215, -3210141867, -3220540393, -2142484045, 1071035213, 2149091561, 2138693035, 3216749383, -3217163002, -2139106654, -2149505180, -1071448832, 1071448832, 2149505180, 2139106654, 3217163002, -3216749383, -2138693035, -2149091561, -1071035213, 2142484045, 3220540393, 3210141867, 4288198215, -2145714170, -1067657822, -1078056348, 0;
  0, -3222399189, -3212333720, -6434732909, 2145714170, -1076685019, -1066619550, -4289018739, 2142141511, -1080257678, -1070192209, -4292591398, 4287855681, 1065456492, 1075521961, -2146877228, 2146877228, -1075521961, -1065456492, -4287855681, 4292591398, 1070192209, 1080257678, -2142141511, 4289018739, 1066619550, 1076685019, -2145714170, 6434732909, 3212333720, 3222399189, 0;
  0, 1058724423, -4271058143, -3212333720, 1067657822, 2126382245, -3203400321, -2144675898, 1070846803, 2129571226, -3200211340, -2141486917, 2138504625, 3197229048, -2132553518, -1073829095, 1073829095, 2132553518, -3197229048, -2138504625, 2141486917, 3200211340, -2129571226, -1070846803, 2144675898, 3203400321, -2126382245, -1067657822, 3212333720, 4271058143, -1058724423, 0;
  0, -4281123612, 1058724423, -3222399189, 1078056348, -3203067264, 2136780771, -2144342841, 1071294708, -3209828904, 2130019131, -2151104481, 2149351056, -2131772556, 3208075479, -1073048133, 1073048133, -3208075479, 2131772556, -2149351056, 2151104481, -2130019131, 3209828904, -1071294708, 2144342841, -2136780771, 3203067264, -1078056348, 3222399189, -1058724423, 4281123612, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem basisRow00 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow17 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 17 j = ((basisInt 17 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow18 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 18 j = ((basisInt 18 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow19 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 19 j = ((basisInt 19 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow20 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 20 j = ((basisInt 20 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow21 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 21 j = ((basisInt 21 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow22 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 22 j = ((basisInt 22 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow23 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 23 j = ((basisInt 23 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow24 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 24 j = ((basisInt 24 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow25 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 25 j = ((basisInt 25 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow26 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 26 j = ((basisInt 26 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow27 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 27 j = ((basisInt 27 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow28 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 28 j = ((basisInt 28 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow29 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 29 j = ((basisInt 29 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow30 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 30 j = ((basisInt 30 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow31 : ∀ j : Fin 4,
    Flag7Data.Block03.basis 31 j = ((basisInt 31 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block03.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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
  · exact basisRow24 j
  · exact basisRow25 j
  · exact basisRow26 j
  · exact basisRow27 j
  · exact basisRow28 j
  · exact basisRow29 j
  · exact basisRow30 j
  · exact basisRow31 j

theorem productRow00 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 16 j = intermediate 16 j := by decide +kernel
theorem productRow17 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 17 j = intermediate 17 j := by decide +kernel
theorem productRow18 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 18 j = intermediate 18 j := by decide +kernel
theorem productRow19 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 19 j = intermediate 19 j := by decide +kernel
theorem productRow20 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 20 j = intermediate 20 j := by decide +kernel
theorem productRow21 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 21 j = intermediate 21 j := by decide +kernel
theorem productRow22 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 22 j = intermediate 22 j := by decide +kernel
theorem productRow23 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 23 j = intermediate 23 j := by decide +kernel
theorem productRow24 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 24 j = intermediate 24 j := by decide +kernel
theorem productRow25 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 25 j = intermediate 25 j := by decide +kernel
theorem productRow26 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 26 j = intermediate 26 j := by decide +kernel
theorem productRow27 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 27 j = intermediate 27 j := by decide +kernel
theorem productRow28 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 28 j = intermediate 28 j := by decide +kernel
theorem productRow29 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 29 j = intermediate 29 j := by decide +kernel
theorem productRow30 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 30 j = intermediate 30 j := by decide +kernel
theorem productRow31 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block03.numerator) 31 j = intermediate 31 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block03.numerator = intermediate := by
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
  · exact productRow24 j
  · exact productRow25 j
  · exact productRow26 j
  · exact productRow27 j
  · exact productRow28 j
  · exact productRow29 j
  · exact productRow30 j
  · exact productRow31 j

theorem expansionRow00 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel
theorem expansionRow16 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 16 j = expanded 16 j := by decide +kernel
theorem expansionRow17 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 17 j = expanded 17 j := by decide +kernel
theorem expansionRow18 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 18 j = expanded 18 j := by decide +kernel
theorem expansionRow19 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 19 j = expanded 19 j := by decide +kernel
theorem expansionRow20 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 20 j = expanded 20 j := by decide +kernel
theorem expansionRow21 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 21 j = expanded 21 j := by decide +kernel
theorem expansionRow22 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 22 j = expanded 22 j := by decide +kernel
theorem expansionRow23 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 23 j = expanded 23 j := by decide +kernel
theorem expansionRow24 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 24 j = expanded 24 j := by decide +kernel
theorem expansionRow25 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 25 j = expanded 25 j := by decide +kernel
theorem expansionRow26 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 26 j = expanded 26 j := by decide +kernel
theorem expansionRow27 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 27 j = expanded 27 j := by decide +kernel
theorem expansionRow28 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 28 j = expanded 28 j := by decide +kernel
theorem expansionRow29 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 29 j = expanded 29 j := by decide +kernel
theorem expansionRow30 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 30 j = expanded 30 j := by decide +kernel
theorem expansionRow31 : ∀ j : Fin 32,
    (intermediate * basisIntᵀ) 31 j = expanded 31 j := by decide +kernel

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
  · exact expansionRow24 j
  · exact expansionRow25 j
  · exact expansionRow26 j
  · exact expansionRow27 j
  · exact expansionRow28 j
  · exact expansionRow29 j
  · exact expansionRow30 j
  · exact expansionRow31 j

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block03.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block03.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block03.numerator expanded Flag7Data.Block03.basis
    Flag7Data.Block03.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block03
