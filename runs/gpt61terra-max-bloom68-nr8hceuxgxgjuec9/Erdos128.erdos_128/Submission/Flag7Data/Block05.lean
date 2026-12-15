import Submission.Flag7PSD
import Submission.Flag7Data.Block04

set_option Elab.async false

/-!
# Exact certificate block 5

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 72; 20 flags, rank dimension 14.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block05
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 14) (Fin 14) ℤ :=
  !![146119110518, 125901179517, -20424661513, -112807084460, 125665846011, 33283341434, -40613800368, -133002488413, 105460773564, 13093728708, -13094133362, -33283422280, -33518808238, -53707861900;
  125901179517, 220465682900, -75296839509, -188233786474, 50631204182, -62237831883, 19162195780, -93676274648, 145046324681, 32211708158, -32211050327, 62245365682, -107505589199, -13050274833;
  -20424661513, -75296839509, 115357887417, 95037682740, 94914740179, 74582453752, 60479880594, 40165110611, 40047211687, 19740768446, -19740093519, -74597238102, 95584765459, 40738211855;
  -112807084460, -188233786474, 95037682740, 221421668682, -17818966839, 108496883464, 19702888512, 145961521389, -93094941171, 33167664608, -33166944737, -108501400040, 61869982019, -13465611308;
  125665846011, 50631204182, 94914740179, -17818966839, 220684347083, 107881981400, 19859476414, -92821073316, 145509050646, 32832352084, -32831674661, -107886605364, 62082402143, -12973663586;
  33283341434, -62237831883, 74582453752, 108496883464, 107881981400, 141785856066, -20918101772, 12975194463, 12366229915, 46259023413, -46258301173, -141756780165, 28333495041, -67177848011;
  -40613800368, 19162195780, 60479880594, 19702888512, 19859476414, -20918101772, 120277620044, 79478828825, 79636044733, 38862072514, -38856302334, 20926670692, 21623443113, 81403695143;
  -133002488413, -93676274648, 40165110611, 145961521389, -92821073316, 12975194463, 79478828825, 185307236663, -53529124699, 52285466678, -52283684378, -12972096328, -12117015755, 27192097348;
  105460773564, 145046324681, 40047211687, -93094941171, 145509050646, 12366229915, 79636044733, -53529124699, 185130783976, 51951676393, -51949936475, -12363239515, -11901074216, 27683150782;
  13093728708, 32211708158, 19740768446, 33167664608, 32832352084, 46259023413, 38862072514, 52285466678, 51951676393, 65390219647, -65371108378, -46256698394, -45636227812, -26525491763;
  -13094133362, -32211050327, -19740093519, -33166944737, -32831674661, -46258301173, -38856302334, -52283684378, -51949936475, -65371108378, 65395207452, 46256544378, 45636093259, 26504407482;
  -33283422280, 62245365682, -74597238102, -108501400040, -107886605364, -141756780165, 20926670692, -12972096328, -12363239515, -46256698394, 46256544378, 141796184870, -28343342877, 67182139297;
  -33518808238, -107505589199, 95584765459, 61869982019, 62082402143, 28333495041, 21623443113, -12117015755, -11901074216, -45636227812, 45636093259, -28343342877, 141252043580, 67258415674;
  -53707861900, -13050274833, 40738211855, -13465611308, -12973663586, -67177848011, 81403695143, 27192097348, 27683150782, -26525491763, 26504407482, 67182139297, 67258415674, 107930928448]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 14) (Fin 14) ℤ :=
  !![827269, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -814222, 944975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -334313, 566309, 1099134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  275913, 885606, -566296, 1448325, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -25732496, -2137, -25759238, 16940, 25751353, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -12269888, -16404, 20488575, -32785872, -20507325, 32809037, 0, 0, 0, 0, 0, 0, 0, 0;
  13754368, -32914645, -26309769, -25773020, -6609493, 25773159, 32938557, 0, 0, 0, 0, 0, 0, 0;
  35458295, -23471269, 13603190, -25108165, 1363362, -13336489, -14979048, 38468556, 0, 0, 0, 0, 0, 0;
  -4068645, -22698292, 4018991, -15686932, -7092121, -3942727, -34738042, 19637199, 37816478, 0, 0, 0, 0, 0;
  -20506998, -18127948, 10848327, -19526279, 1180021, -10635546, 7150541, -37114544, -19188663, 67291635, 0, 0, 0, 0;
  14906671, 13177249, -4683063, 14161307, -890161, 4592928, -11177929, 29786610, 16756177, 11052249, 59603761, 0, 0, 0;
  4916643, 4346259, 21685447, 15479376, 10514833, 11006610, -32830561, 4927566, 629853, 16170926, -6757020, 54346597, 0, 0;
  9733685, 8604510, -7253119, 2952638, -6875639, -11398626, -37614047, 9043714, 535106, 44579147, -26061533, 20031493, 51216961, 0;
  7435447, 6572821, -34806596, 8384833, 877123, 37009713, -71831836, 2912054, -3587512, 94381637, 95497855, -62160383, -67048683, 176406621]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 20) (Fin 14) ℚ :=
  !![0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1;
  -1, 0, 0, 0, 0, 0, 1, -1, -1, 0, -1, 0, 0, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, -2, -1, 0, 0, -2;
  0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 1, -1, -1, 2;
  0, -1, 0, -1, -1, 0, 1, 0, 0, 0, -1, 0, 0, -1;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 1, 0, 0, -1, -2, 1, 1, -3;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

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
def matrix : Matrix (Fin 20) (Fin 20) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 20 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 20 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block05
