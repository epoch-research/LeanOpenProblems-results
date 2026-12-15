import Submission.Flag7PSD
import Submission.Flag7Data.Block14

set_option Elab.async false

/-!
# Exact certificate block 15

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 106; 13 flags, rank dimension 12.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block15
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 12) (Fin 12) ℤ :=
  !![500948030899, -377576571889, 123182658212, -466496822120, -4678633288, 378767245087, 48214930360, -79021666457, -44079114282, 330209625628, -497109154036, -122957985087;
  -377576571889, 490408670435, 112971182500, 405412337829, 29184470637, -471005450452, -13535163304, -99366249718, -14140798677, -477547668348, 349419870886, -113831803223;
  123182658212, 112971182500, 236368228720, -60487507400, 24396918753, -92359435855, 34837433736, -178596677548, -58138522982, -147692774445, -147448041011, -236972489297;
  -466496822120, 405412337829, -60487507400, 2091206136078, -470894488886, -1823900302275, 583315438927, 167056404670, -108030686887, -991337217740, 940915765032, 58053567338;
  -4678633288, 29184470637, 24396918753, -470894488886, 607909085456, 602822666000, -464986544545, 117813062873, -142525417768, 437031600887, -604140128745, -24749049309;
  378767245087, -471005450452, -92359435855, -1823900302275, 602822666000, 2162135027086, -478772411565, 209836067434, -119739515626, 953863594293, -983726371376, 89302362215;
  48214930360, -13535163304, 34837433736, 583315438927, -464986544545, -478772411565, 602761302683, 102555480626, -137394287822, -590294561242, 417765087910, -34930830643;
  -79021666457, -99366249718, -178596677548, 167056404670, 117813062873, 209836067434, 102555480626, 400488514764, -221488417375, -3279416014, -38976668799, 179219607414;
  -44079114282, -14140798677, -58138522982, -108030686887, -142525417768, -119739515626, -137394287822, -221488417375, 279782093266, 151423627239, 186572955937, 58279963727;
  330209625628, -477547668348, -147692774445, -991337217740, 437031600887, 953863594293, -590294561242, -3279416014, 151423627239, 1069740390287, -769316734359, 148581989482;
  -497109154036, 349419870886, -147448041011, 940915765032, -604140128745, -983726371376, 417765087910, -38976668799, 186572955937, -769316734359, 1103153121355, 147510354676;
  -122957985087, -113831803223, -236972489297, 58053567338, -24749049309, 89302362215, -34930830643, 179219607414, 58279963727, 148581989482, 147510354676, 237839241448]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 12) (Fin 12) ℤ :=
  !![446790, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  525374, 697037, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -19453669, -19460929, 19461234, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  575454, 329907, -394422, 246778, 0, 0, 0, 0, 0, 0, 0, 0;
  84577, -69735, -23818, 136317, 464607, 0, 0, 0, 0, 0, 0, 0;
  992099, 1129829, -735713, 376175, -235209, 513820, 0, 0, 0, 0, 0, 0;
  -1149521, -1033647, 554717, -524664, 808573, -451312, 979134, 0, 0, 0, 0, 0;
  -388281, -380526, 16527926, 864088, -16130586, 863961, -16125616, 15277359, 0, 0, 0, 0;
  17921987, 17918242, 13531208, -43752, 15578007, -41676, 15574913, 31495903, 47031605, 0, 0, 0;
  -2085834, 28082425, 14984626, 20347, 403472, -14789, 30571779, 12910015, 13331512, 30141735, 0, 0;
  44773516, 34923877, 45919469, 2060, 52357619, 11552, 42507766, 39561028, 40801380, 41277314, 51120986, 0;
  5634336, 5636263, 16747638, 255003, 10849331, 255776, 10851037, -15357463, -1944643, -2304791, -2306684, 39791240]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 13) (Fin 12) ℚ :=
  !![-1, -1, -1, 0, -1, 0, -1, -1, -1, -1, -1, 0;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 12, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 12, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 12, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 12, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 12, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 12, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 12, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 12, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 12, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 12, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 12, numerator 10 j = numerator j 10 := by
  decide +kernel

theorem symmetric_row11 : ∀ j : Fin 12, numerator 11 j = numerator j 11 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 12), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 12), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 12), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 12), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 12), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 12), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 12), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 12), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 12), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 12), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 12), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 11. -/
theorem row11 :
    (∑ j ∈ Finset.univ.erase (11 : Fin 12), |(congruence * numerator * congruenceᵀ) 11 j|) <
      (congruence * numerator * congruenceᵀ) 11 11 := by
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

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 13) (Fin 13) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 13 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 13 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block15
