import Submission.Flag7PSD
import Submission.Flag7Data.Block10

set_option Elab.async false

/-!
# Exact certificate block 11

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 332; 14 flags, rank dimension 11.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block11
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 11) (Fin 11) ℤ :=
  !![299589516243, -187480023792, -59986875541, -15422291231, 112069644727, -45689100603, 126364332525, -233174538149, -61111863807, -66379792730, -112069704160;
  -187480023792, 255893326562, 172247413863, 151984499277, 68376159211, -78443998617, -182327606880, 177401774719, 73542121237, 10068571568, -68374919756;
  -59986875541, 172247413863, 300678350830, -16149675716, 112250462681, -43784087048, -232177962114, 128449513266, -59934405023, -68465178139, -112250440177;
  -15422291231, 151984499277, -16149675716, 304734457536, 136574311837, -158818442836, -6082260638, -6809629336, 145897434295, 22233151453, -136564680111;
  112069644727, 68376159211, 112250462681, 136574311837, 180476110258, -124140669874, -55949527819, -55768816933, 12415748660, -56306238214, -180454381013;
  -45689100603, -78443998617, -43784087048, -158818442836, -124140669874, 254978655760, 174587788270, 176493181938, 96140116914, -130806257792, 124148301403;
  126364332525, -182327606880, -232177962114, -6082260638, -55949527819, 174587788270, 350850119033, -7734757319, 168505300854, -118638130353, 55950857656;
  -233174538149, 177401774719, 128449513266, -6809629336, -55768816933, 176493181938, -7734757319, 353932651770, 169683155431, -120723788762, 55770228773;
  -61111863807, 73542121237, -59934405023, 145897434295, 12415748660, 96140116914, 168505300854, 169683155431, 242056843357, -108564005875, -12434282148;
  -66379792730, 10068571568, -68465178139, 22233151453, -56306238214, -130806257792, -118638130353, -120723788762, -108564005875, 187125113773, 56294882599;
  -112069704160, -68374919756, -112250440177, -136564680111, -180454381013, 124148301403, 55950857656, 55770228773, -12434282148, 56294882599, 180474857395]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 11) (Fin 11) ℤ :=
  !![577746, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  531610, 849503, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -324977, -774087, 796280, 0, 0, 0, 0, 0, 0, 0, 0;
  -20115470, -40237576, 20118813, 20132743, 0, 0, 0, 0, 0, 0, 0;
  -23073932, -2567396, -20506768, -20509270, 43588394, 0, 0, 0, 0, 0, 0;
  88897, -66033, 150937, 417086, 124426, 820115, 0, 0, 0, 0, 0;
  -9942267, 22134539, 8970324, -32075512, 976342, -41042293, 41049581, 0, 0, 0, 0;
  14965032, -3805464, -17419079, -17372021, 2459187, -36089546, -48223, 36144825, 0, 0, 0;
  -11666895, -29871529, 3539104, -22959817, 8129763, -3645356, -37519600, -22855054, 64022901, 0, 0;
  16193504, 2542906, 14899054, -7229436, 21782238, 16357540, 15637447, 14389080, 6492931, 52880948, 0;
  5637876, -19757964, 15695637, -37142964, 72029135, -31414084, -24322032, -14622466, 77163685, 6805947, 86561178]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 14) (Fin 11) ℚ :=
  !![0, 0, 0, -1, 1, -1, 0, 0, 1, 0, 1;
  0, 0, 0, 0, -1, 0, 0, 0, -1, -1, -1;
  0, -1, 0, 0, 1, 0, -1, -1, 2, 0, 1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 11, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 11, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 11, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 11, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 11, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 11, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 11, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 11, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 11, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 11, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 11, numerator 10 j = numerator j 10 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 11), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 11), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 11), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 11), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 11), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 11), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 11), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 11), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 11), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 11), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 11), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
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

end FiniteFlagAlgebra.Flag7Data.Block11
