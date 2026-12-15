import Submission.Flag7PSD
import Submission.Flag7Data.Block13

set_option Elab.async false

/-!
# Exact certificate block 14

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 492; 11 flags, rank dimension 4.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block14
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 4) (Fin 4) ℤ :=
  !![215740340746, -86992563579, -10289611521, -18670697582;
  -86992563579, 215738310068, -10282929064, -18661829833;
  -10289611521, -10282929064, 288572420479, 14940507350;
  -18670697582, -18661829833, 14940507350, 26985135139]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 4) (Fin 4) ℤ :=
  !![680823, 0, 0, 0;
  299999, 743992, 0, 0;
  47173, 47160, 590355, 0;
  308601, 308542, -90783, 2178336]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 11) (Fin 4) ℚ :=
  !![0, 0, 0, 0;
  0, -1, 0, -1;
  -1, 0, 0, -1;
  -1, -1, 0, -2;
  1, 1, 0, 1;
  1, 0, 0, 0;
  0, 1, 0, 0;
  0, 0, 0, -1;
  0, 0, -1, 1;
  0, 0, 1, 0;
  0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 4, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 4, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 4, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 4, numerator 3 j = numerator j 3 := by
  decide +kernel

/-- Exact symmetry of the integer numerator. -/
theorem numerator_symmetric : ∀ i j, numerator i j = numerator j i := by
  intro i
  fin_cases i
  · exact symmetric_row00
  · exact symmetric_row01
  · exact symmetric_row02
  · exact symmetric_row03

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 4), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 4), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 4), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 4), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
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

end FiniteFlagAlgebra.Flag7Data.Block14
