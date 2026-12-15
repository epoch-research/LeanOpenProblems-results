import Submission.Flag7PSD
import Submission.Flag7Data.Block11

set_option Elab.async false

/-!
# Exact certificate block 12

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 108; 14 flags, rank dimension 10.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block12
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 10) (Fin 10) ℤ :=
  !![231178911387, -25095571794, -203745501641, 206037503883, -13727991082, -38826408101, -13681446015, -38779878258, -27412874606, -52507588110;
  -25095571794, 102023795037, 76127817172, 76897617182, -25046084578, 76947293071, -25963249048, 76030255921, -51021184102, 50980469148;
  -203745501641, 76127817172, 281310047326, -127623473938, -38508863176, 37608378784, -39028031226, 37089305853, -77542391482, -1420960078;
  206037503883, 76897617182, -127623473938, 282967366205, -38776839539, 38109974139, -39647251586, 37239674205, -78429777230, -1538594983;
  -13727991082, -25046084578, -38508863176, -38776839539, 233301478591, 208209317450, -181039183928, -206089833067, 52236827030, 27190763845;
  -38826408101, 76947293071, 37608378784, 38109974139, 208209317450, 285188803502, -207006270485, -130064984075, 1220188702, 78163110676;
  -13681446015, -25963249048, -39028031226, -39647251586, -181039183928, -207006270485, 233773453457, 207764774996, 52709555693, 26746170437;
  -38779878258, 76030255921, 37089305853, 37239674205, -206089833067, -130064984075, 207764774996, 283827998377, 1692837477, 77718564667;
  -27412874606, -51021184102, -77542391482, -78429777230, 52236827030, 1220188702, 52709555693, 1692837477, 104971464239, 53917871373;
  -52507588110, 50980469148, -1420960078, -1538594983, 27190763845, 78163110676, 26746170437, 77718564667, 53917871373, 104919662503]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 10) (Fin 10) ℤ :=
  !![657697, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  108937, 1003521, 0, 0, 0, 0, 0, 0, 0, 0;
  966625, -639386, 1175530, 0, 0, 0, 0, 0, 0, 0;
  -30320713, -30332406, 11249, 30337158, 0, 0, 0, 0, 0, 0;
  165393, -184791, 347255, 181585, 694537, 0, 0, 0, 0, 0;
  6404061, -24591128, -433, -6403894, -30997431, 31004426, 0, 0, 0, 0;
  26828934, -42538392, 46379742, 19553290, 23398389, 22996172, 46397484, 0, 0, 0;
  25596707, -54634012, 33475673, 7881342, 26034882, 7454782, -5822171, 39315020, 0, 0;
  10321275, 17423128, 23743039, 13422725, -21860382, -15423659, -21860396, -15423682, 61030440, 0;
  7866583, 43936238, 20078610, 12212762, -110613421, -107689971, -110613459, -107689929, 79154671, 159229477]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 14) (Fin 10) ℚ :=
  !![0, -1, 0, 0, 1, 1, 1, 1, -1, -1;
  -1, 1, -1, -1, 0, 0, 0, 0, -1, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, -2, -2, -2, -2, 1, 2;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 1, 1, 1, -1, -2;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 10, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 10, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 10, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 10, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 10, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 10, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 10, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 10, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 10, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 10, numerator 9 j = numerator j 9 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 10), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 10), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 10), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 10), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 10), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 10), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 10), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 10), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 10), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 10), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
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

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 14) (Fin 14) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 14 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 14 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block12
