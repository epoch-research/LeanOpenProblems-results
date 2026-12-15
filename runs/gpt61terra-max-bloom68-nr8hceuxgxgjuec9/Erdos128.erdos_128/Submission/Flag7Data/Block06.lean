import Submission.Flag7PSD
import Submission.Flag7Data.Block05

set_option Elab.async false

/-!
# Exact certificate block 6

Transcribed from `flag7_all_19over80.json`, SHA-256
`20a075e31a134cc1e0dd845f01461f46ed073cfe8f063c174ad591ca035bf8db`.
Root count 5, extension count 1, root mask 328; 18 flags, rank dimension 13.
All the integer row checks below are kernel computations, not native evaluation.
-/

namespace FiniteFlagAlgebra.Flag7Data.Block06
open Finset Matrix FiniteFlagAlgebra.Flag7PSD
open scoped Matrix BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact integer numerator. -/
def numerator : Matrix (Fin 13) (Fin 13) ℤ :=
  !![220520024506, 31403006979, 32084436771, -11768321557, -6092494571, -5411279087, -205877981931, 236775601985, 36325094683, 37006129739, 17533894491, -19280141759, -33099712850;
  31403006979, 274646248278, 30266781956, -30101380483, -32257408838, -276614116540, -19057837546, -34049573798, 223475502231, -20850950202, 8671643490, -6470615015, -33984986800;
  32084436771, 30266781956, 273292179895, -30535550874, -275533208567, -32530665735, -20140382842, -33486088072, -21094916143, 221875267039, 8303415448, -6121756450, -34093736886;
  -11768321557, -30101380483, -30535550874, 53598356665, 42491368421, 42057228049, 23291412521, 42844885441, 24078727753, 23645094580, 11630676340, -11690927667, 41810397747;
  -6092494571, -32257408838, -275533208567, 42491368421, 323642785852, 80350065264, 36234322178, 80667103809, 36550313612, -206710482652, 34741172881, -37496281028, 1752968040;
  -5411279087, -276614116540, -32530665735, 42057228049, 80350065264, 324450567886, 35152016098, 81230386500, -208037836105, 36033407287, 34372967830, -37147444275, 1644227586;
  -205877981931, -19057837546, -20140382842, 23291412521, 36234322178, 35152016098, 232140650753, -207642635167, -10671058902, -11753003480, 23644402145, -22083768394, 3035941653;
  236775601985, -34049573798, -33486088072, 42844885441, 80667103809, 81230386500, -207642635167, 324134240475, 35230880781, 35794734783, 33769795688, -36536819287, 3051082857;
  36325094683, 223475502231, -21094916143, 24078727753, 36550313612, -208037836105, -10671058902, 35230880781, 232613692712, -11991145118, 23041079984, -21472991684, 4442608355;
  37006129739, -20850950202, 221875267039, 23645094580, -206710482652, 36033407287, -11753003480, 35794734783, -11991145118, 230768633468, 22673081487, -21124376744, 4334135431;
  17533894491, 8671643490, 8303415448, 11630676340, 34741172881, 34372967830, 23644402145, 33769795688, 23041079984, 22673081487, 41667545447, -41934820054, -30657364881;
  -19280141759, -6470615015, -6121756450, -11690927667, -37496281028, -37147444275, -22083768394, -36536819287, -21472991684, -21124376744, -41934820054, 42304670299, 30986328134;
  -33099712850, -33984986800, -34093736886, 41810397747, 1752968040, 1644227586, 3035941653, 3051082857, 4442608355, 4334135431, -30657364881, 30986328134, 73228612651]

/-- Exact integer strict-congruence witness. -/
def congruence : Matrix (Fin 13) (Fin 13) ℤ :=
  !![673404, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -86637, 608384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -80876, -58299, 612932, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  36938, 139237, 142504, 1452228, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  -207238, -8874, 1585092, -409955, 1592526, 0, 0, 0, 0, 0, 0, 0, 0;
  -4633, 35453474, -35418046, -9181, -35421210, 35456978, 0, 0, 0, 0, 0, 0, 0;
  43044530, -21514097, -21514002, -2370895, -19140683, -19140775, 40676525, 0, 0, 0, 0, 0, 0;
  -13513219, -10299344, -10299241, -30592778, -13809567, -13809625, 24115971, 34124590, 0, 0, 0, 0, 0;
  -11041287, -5979300, -6697241, -21181679, -9228726, 31284166, -24580427, -16070284, 39800063, 0, 0, 0, 0;
  -8482708, -5336752, -4402232, -16273499, 34838387, -17893872, -18884554, -12346469, -10613405, 41190853, 0, 0, 0;
  -12087739, -17793718, -17793645, 22713145, -23977447, -23977514, -22441277, -5728402, -10811001, -10811018, 75037156, 0, 0;
  9812884, 15272963, 15272871, -26074316, 22676340, 22676306, 21085299, 7021087, 11656383, 11656414, -4247496, 66456446, 0;
  12983601, 14156855, 14156925, -90044040, 13938082, 13938112, 10864858, -632613, -1703109, -1703192, 86541117, 31194895, 92620127]

/-- Exact rectangular change of basis. -/
def basis : Matrix (Fin 18) (Fin 13) ℚ :=
  !![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1;
  0, 0, -1, 1, -1, 0, 0, 0, 0, -1, 0, -1, -1;
  0, -1, 0, 1, 0, -1, 0, 0, -1, 0, 0, -1, -1;
  -1, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, -1, -1;
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, -1, -2;
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]

/-- Positive common denominator of the rational numerator. -/
def denominator : ℚ := 100000000000

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

theorem symmetric_row00 : ∀ j : Fin 13, numerator 0 j = numerator j 0 := by
  decide +kernel

theorem symmetric_row01 : ∀ j : Fin 13, numerator 1 j = numerator j 1 := by
  decide +kernel

theorem symmetric_row02 : ∀ j : Fin 13, numerator 2 j = numerator j 2 := by
  decide +kernel

theorem symmetric_row03 : ∀ j : Fin 13, numerator 3 j = numerator j 3 := by
  decide +kernel

theorem symmetric_row04 : ∀ j : Fin 13, numerator 4 j = numerator j 4 := by
  decide +kernel

theorem symmetric_row05 : ∀ j : Fin 13, numerator 5 j = numerator j 5 := by
  decide +kernel

theorem symmetric_row06 : ∀ j : Fin 13, numerator 6 j = numerator j 6 := by
  decide +kernel

theorem symmetric_row07 : ∀ j : Fin 13, numerator 7 j = numerator j 7 := by
  decide +kernel

theorem symmetric_row08 : ∀ j : Fin 13, numerator 8 j = numerator j 8 := by
  decide +kernel

theorem symmetric_row09 : ∀ j : Fin 13, numerator 9 j = numerator j 9 := by
  decide +kernel

theorem symmetric_row10 : ∀ j : Fin 13, numerator 10 j = numerator j 10 := by
  decide +kernel

theorem symmetric_row11 : ∀ j : Fin 13, numerator 11 j = numerator j 11 := by
  decide +kernel

theorem symmetric_row12 : ∀ j : Fin 13, numerator 12 j = numerator j 12 := by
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

/-- Kernel-checked strict diagonal dominance in row 0. -/
theorem row00 :
    (∑ j ∈ Finset.univ.erase (0 : Fin 13), |(congruence * numerator * congruenceᵀ) 0 j|) <
      (congruence * numerator * congruenceᵀ) 0 0 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 1. -/
theorem row01 :
    (∑ j ∈ Finset.univ.erase (1 : Fin 13), |(congruence * numerator * congruenceᵀ) 1 j|) <
      (congruence * numerator * congruenceᵀ) 1 1 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 2. -/
theorem row02 :
    (∑ j ∈ Finset.univ.erase (2 : Fin 13), |(congruence * numerator * congruenceᵀ) 2 j|) <
      (congruence * numerator * congruenceᵀ) 2 2 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 3. -/
theorem row03 :
    (∑ j ∈ Finset.univ.erase (3 : Fin 13), |(congruence * numerator * congruenceᵀ) 3 j|) <
      (congruence * numerator * congruenceᵀ) 3 3 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 4. -/
theorem row04 :
    (∑ j ∈ Finset.univ.erase (4 : Fin 13), |(congruence * numerator * congruenceᵀ) 4 j|) <
      (congruence * numerator * congruenceᵀ) 4 4 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 5. -/
theorem row05 :
    (∑ j ∈ Finset.univ.erase (5 : Fin 13), |(congruence * numerator * congruenceᵀ) 5 j|) <
      (congruence * numerator * congruenceᵀ) 5 5 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 6. -/
theorem row06 :
    (∑ j ∈ Finset.univ.erase (6 : Fin 13), |(congruence * numerator * congruenceᵀ) 6 j|) <
      (congruence * numerator * congruenceᵀ) 6 6 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 7. -/
theorem row07 :
    (∑ j ∈ Finset.univ.erase (7 : Fin 13), |(congruence * numerator * congruenceᵀ) 7 j|) <
      (congruence * numerator * congruenceᵀ) 7 7 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 8. -/
theorem row08 :
    (∑ j ∈ Finset.univ.erase (8 : Fin 13), |(congruence * numerator * congruenceᵀ) 8 j|) <
      (congruence * numerator * congruenceᵀ) 8 8 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 9. -/
theorem row09 :
    (∑ j ∈ Finset.univ.erase (9 : Fin 13), |(congruence * numerator * congruenceᵀ) 9 j|) <
      (congruence * numerator * congruenceᵀ) 9 9 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 10. -/
theorem row10 :
    (∑ j ∈ Finset.univ.erase (10 : Fin 13), |(congruence * numerator * congruenceᵀ) 10 j|) <
      (congruence * numerator * congruenceᵀ) 10 10 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 11. -/
theorem row11 :
    (∑ j ∈ Finset.univ.erase (11 : Fin 13), |(congruence * numerator * congruenceᵀ) 11 j|) <
      (congruence * numerator * congruenceᵀ) 11 11 := by
  decide +kernel

/-- Kernel-checked strict diagonal dominance in row 12. -/
theorem row12 :
    (∑ j ∈ Finset.univ.erase (12 : Fin 13), |(congruence * numerator * congruenceᵀ) 12 j|) <
      (congruence * numerator * congruenceᵀ) 12 12 := by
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

end FiniteFlagAlgebra.Flag7Data.Block06
