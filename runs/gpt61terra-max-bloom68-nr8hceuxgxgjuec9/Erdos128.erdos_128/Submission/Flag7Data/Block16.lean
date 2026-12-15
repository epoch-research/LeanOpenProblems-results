import Submission.Flag7PSD
import Submission.Flag7Data.Block15

set_option Elab.async false

/-!
# Exact certificate block 16

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 358; 11 flags, rank dimension 9.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block16
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 9) (Fin 9) ℤ :=
  !![39023100, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 375738390774, -194116698265, 181596733342, 6305075615, -187794250455, 6722836173, -187909429210, 13043120374;
  0, -194116698265, 375595873829, 181454147351, -194705810992, 180864992751, 6829741306, 13241932256, -187858606938;
  0, 181596733342, 181454147351, 363078564198, -188383407408, -6937296174, 13567922900, -174673334760, -174821310419;
  0, 6305075615, -194705810992, -188383407408, 376246971627, 181516075686, -194652112429, -187828769994, 181569792940;
  0, -187794250455, 180864992751, -6937296174, 181516075686, 362408584288, -187804935955, -174592552129, -6296802047;
  0, 6722836173, 6829741306, 13567922900, -194652112429, -187804935955, 375421692878, 181074472220, 180744520158;
  0, -187909429210, 13241932256, -174673334760, -187828769994, -174592552129, 181074472220, 362523835836, -6762241049;
  0, 13043120374, -187858606938, -174821310419, 181569792940, -6296802047, 180744520158, -6762241049, 362341857464]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 9) (Fin 9) ℤ :=
  !![50621979, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 515890, 0, 0, 0, 0, 0, 0, 0;
  0, 311363, 602683, 0, 0, 0, 0, 0, 0;
  0, -35878176, -35878170, 35883113, 0, 0, 0, 0, 0;
  0, 148470, 374860, 71236, 641489, 0, 0, 0, 0;
  0, -156066, -36035028, 157364, -35878137, 35883542, 0, 0, 0;
  0, 238941, 329658, -89193, 420173, 88774, 659255, 0, 0;
  0, 25317007, 220553, 25097659, 25316998, 25097661, -5, 50417058, 0;
  0, -11076229, -22643531, 33722399, -34210763, 11569944, -45286962, 22646154, 45292289]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 11) (Fin 9) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, -1, -1, 0, -1, 0, -1, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, 0, -1, 0, -1, -1;
  0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 9, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 9, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 9, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 9, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 9, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 9, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 9, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 9, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 9, numerator 8 j = numerator j 8 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 9), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 9), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 9), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 9), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 9), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 9), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 9), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 9), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 9), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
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

/-- The actual rational flag matrix, including the stored basis and denominator. -/
def matrix : Matrix (Fin 11) (Fin 11) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 11 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 11 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block16
