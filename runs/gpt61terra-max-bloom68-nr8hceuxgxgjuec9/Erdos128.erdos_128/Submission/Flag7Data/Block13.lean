import Submission.Flag7PSD
import Submission.Flag7Data.Block12

set_option Elab.async false

/-!
# Exact certificate block 13

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 364; 12 flags, rank dimension 10.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block13
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 10) (Fin 10) ℤ :=
  !![411659508568, -255953864309, -104602412332, 307014636149, -360553198293, 51065667264, 5633406027, -98966938193, -56698995020, -51066605257;
  -255953864309, 411666775305, -106215901086, -362168705484, 305406419997, 49458354607, 5602763807, -100611844136, -55060554071, -49458645120;
  -104602412332, -106215901086, 309755291470, 205098880236, 203485123304, 98893732380, -141092565188, 168635738933, 42192233971, -98879670837;
  307014636149, -362168705484, 205098880236, 512152054631, -157065631453, 149945031099, -135425344304, 69671346938, -14520370121, -149944166275;
  -360553198293, 305406419997, 203485123304, -157065631453, 508927819253, 148337474549, -135455862481, 68026296851, -12881809300, -148335962261;
  51065667264, 49458354607, 98893732380, 149945031099, 148337474549, 199436369194, -129826071945, -30953769273, -69579573255, -199412230745;
  5633406027, 5602763807, -141092565188, -135425344304, -135455862481, -129826071945, 360851603280, 219747106327, -231000935370, 129829750110;
  -98966938193, -100611844136, 168635738933, 69671346938, 68026296851, -30953769273, 219747106327, 388403619760, -188806056312, 30934790131;
  -56698995020, -55060554071, 42192233971, -14520370121, -12881809300, -69579573255, -231000935370, -188806056312, 300599360003, 69571199068;
  -51066605257, -49458645120, -98879670837, -149944166275, -148335962261, -199412230745, 129829750110, 30934790131, 69571199068, 199431425428]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 10) (Fin 10) ℤ :=
  !![492868, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  391266, 629286, 0, 0, 0, 0, 0, 0, 0, 0;
  522857, 524722, 773736, 0, 0, 0, 0, 0, 0, 0;
  -27208052, 11791, -27208227, 27221586, 0, 0, 0, 0, 0, 0;
  12245715, -29836749, -17598792, -12238956, 29846453, 0, 0, 0, 0, 0;
  -21845826, -21845864, -5660303, -16188724, -16188707, 38043412, 0, 0, 0, 0;
  128767, 128682, 279051, 33710, 35033, 153990, 627754, 0, 0, 0;
  -1035480, -1035493, -35689400, -10062682, -10062642, 11102315, -44714413, 44719484, 0, 0;
  12981748, 12981757, -11801404, 2549888, 2549853, 30341028, 23640141, 22235499, 45878413, 0;
  9129499, 9129482, -40728045, 5485172, 5485169, 64334495, -38890134, 44374008, 5484029, 73468850]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 12) (Fin 10) ℚ :=
  !![0, 0, -1, 0, 0, 1, -1, 1, 0, 1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, -1, 0, -1, -1, -1;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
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
def matrix : Matrix (Fin 12) (Fin 12) ℚ :=
  fun i j => (basis * asRat numerator * basisᵀ) i j / denominator

/-- Exact PSD for every rational vector. -/
theorem matrix_psd : ∀ x : Fin 12 → ℚ, 0 ≤ quadratic matrix x :=
  rational_basis_nonneg basis numerator congruence denominator denominator_pos
    numerator_symmetric dominance

/-- Exact PSD for every real vector, not only for rational vectors. -/
theorem matrix_psd_real : ∀ x : Fin 12 → ℝ,
    0 ≤ quadratic (fun i j => (matrix i j : ℝ)) x :=
  real_quadratic_nonneg_of_rational matrix matrix_psd

end FiniteFlagAlgebra.Flag7Data.Block13
