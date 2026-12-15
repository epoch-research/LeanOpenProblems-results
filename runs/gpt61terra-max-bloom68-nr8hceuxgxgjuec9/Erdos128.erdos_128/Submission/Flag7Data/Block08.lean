import Submission.Flag7PSD
import Submission.Flag7Data.Block07

set_option Elab.async false

/-!
# Exact certificate block 8

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 68; 18 flags, rank dimension 16.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block08
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 16) (Fin 16) ℤ :=
  !![553379967061, 209764722884, 166888519046, -145483547516, -510895997949, 68464423060, 376232602759, -821600809762, -327882134137, -107189602390, 176426162117, -682559882966, -505728877259, 24006564119, -859093268630, -151583384963;
  209764722884, 662633987933, 218865901299, -566275521986, -167526975570, 91538816388, 230660166551, -740159607964, -573629818314, 120464970228, 401952642018, -1033355314100, -348377658976, -192077139261, -1009403210398, -163070824545;
  166888519046, 218865901299, 643385586341, -203420774960, -195710281325, 161946121175, 209713843387, -947415421042, -185344389511, 211800427271, 179351174913, -1039311096859, -171441598302, 104053082454, -993798824915, 153993870929;
  -145483547516, -566275521986, -203420774960, 1160826438693, 677694968859, 185399366052, -338391753296, 862284090823, 804820260861, 39121844947, -531332827791, 1076835358503, 674253091315, 231462912292, 901370055721, 85092938943;
  -510895997949, -167526975570, -195710281325, 677694968859, 1147623154609, 192689213820, -513374790602, 1009195060198, 702414482231, 182496319858, -336979957191, 869391273786, 752232089768, 87912976228, 863975674354, 77632719015;
  68464423060, 91538816388, 161946121175, 185399366052, 192689213820, 310013351574, -125246319095, -91255304547, 50895578994, 99309123972, -130366298805, -122855751258, 61559626970, 62059704252, -322912794105, -148601449608;
  376232602759, 230660166551, 209713843387, -338391753296, -513374790602, -125246319095, 611291541237, -696338698935, -122276050330, 115111321851, 196017683238, -972351096920, -507968197855, -171455265116, -735293982775, 68979730928;
  -821600809762, -740159607964, -947415421042, 862284090823, 1009195060198, -91255304547, -696338698935, 2454417780114, 1014790018958, 26396200942, -846447047461, 2236967930089, 799221797925, -167550603743, 2359267937500, -50144827028;
  -327882134137, -573629818314, -185344389511, 804820260861, 702414482231, 50895578994, -122276050330, 1014790018958, 1243398067773, 189996346409, -534526847632, 879079344435, 687851732304, 105506853857, 1059691633217, 244520726314;
  -107189602390, 120464970228, 211800427271, 39121844947, 182496319858, 99309123972, 115111321851, 26396200942, 189996346409, 342096000284, -104300838917, -438816544270, 54871431937, -153298995575, -208839838641, 89468467094;
  176426162117, 401952642018, 179351174913, -531332827791, -336979957191, -130366298805, 196017683238, -846447047461, -534526847632, -104300838917, 567381642490, -707378666727, -132160314606, 23618053744, -685319187547, 49755524030;
  -682559882966, -1033355314100, -1039311096859, 1076835358503, 869391273786, -122855751258, -972351096920, 2236967930089, 879079344435, -438816544270, -707378666727, 2883714376205, 1000693765468, 259217658446, 2583926407217, -57012664056;
  -505728877259, -348377658976, -171441598302, 674253091315, 752232089768, 61559626970, -507968197855, 799221797925, 687851732304, 54871431937, -132160314606, 1000693765468, 1142987848873, 228040433172, 996752466294, 221270992631;
  24006564119, -192077139261, 104053082454, 231462912292, 87912976228, 62059704252, -171455265116, -167550603743, 105506853857, -153298995575, 23618053744, 259217658446, 228040433172, 299448286610, 56257859535, 84042437013;
  -859093268630, -1009403210398, -993798824915, 901370055721, 863975674354, -322912794105, -735293982775, 2359267937500, 1059691633217, -208839838641, -685319187547, 2583926407217, 996752466294, 56257859535, 2704017236793, 170153362225;
  -151583384963, -163070824545, 153993870929, 85092938943, 77632719015, -148601449608, 68979730928, -50144827028, 244520726314, 89468467094, 49755524030, -57012664056, 221270992631, 84042437013, 170153362225, 322158661520]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 16) (Fin 16) ℤ :=
  !![425097, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -156975, 414115, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -85344, -113627, 425809, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -29967, 333419, 16174, 385305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  702223, -563947, 37659, -595562, 710965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -169849, -186179, -203886, -179227, -167562, 809031, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -475680, -167856, -242241, -57976, -16517, 625847, 741956, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  2328041, 731284, 2127511, -179415, 114095, -1831284, -1138649, 1473687, 0, 0, 0, 0, 0, 0, 0, 0;
  20503618, 14626593, 17879529, 280096, -4821387, -20799951, -18436591, 10973476, 7455366, 0, 0, 0, 0, 0, 0, 0;
  11717104, -18498307, -22763824, -8735611, 6044894, -2987990, -14458792, -13984003, -979974, 29419053, 0, 0, 0, 0, 0, 0;
  18997622, -11432248, 29492976, -3867342, 4534281, 12882445, 12664362, 30377827, -6677519, -8350334, 28024504, 0, 0, 0, 0, 0;
  10099794, 17454019, 33814278, -6623514, 2063670, 3037381, 28837227, 3451762, -6284624, 16369844, 6515923, 35864652, 0, 0, 0, 0;
  8494798, -8057375, -7847826, -9923776, 10853080, -9661275, 2965485, -3238475, -9834942, -12423556, -27391535, -11442601, 16311080, 0, 0, 0;
  530673, 6474157, -10144472, -880777, -5664773, -980668, 5215417, 15561477, -5386843, 12930964, -727161, -9398388, -602836, 39054248, 0, 0;
  25389657, 25392325, 23579025, -3948365, -3947387, 22904769, 8404397, -250708, -6000613, 17509571, 8402167, -249722, -6002016, 17515744, 41949154, 0;
  19109980, 19113088, 28303332, -8137428, -8136122, 42258121, 21454994, 42355695, -3804768, -21635888, 21452101, 42357183, -3806392, -21628666, -34959124, 70543057]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 18) (Fin 16) ℚ :=
  !![-1, -1, -1, 0, 0, -1, -1, -1, 0, 0, -1, -1, 0, 0, 0, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, -1, 1;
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
def matrix : Matrix (Fin 18) (Fin 18) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 18 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 18 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block08
