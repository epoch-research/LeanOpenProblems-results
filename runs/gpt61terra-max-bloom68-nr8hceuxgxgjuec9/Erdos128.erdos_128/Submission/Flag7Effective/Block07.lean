import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block06

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 7

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block07
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 17) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  0, 0, -1, -1;
  0, -1, 0, -1;
  0, -1, -1, -2;
  -1, 0, 0, -1;
  -1, 0, -1, -2;
  -1, -1, 0, -2;
  -1, -1, -1, -3;
  1, 1, 1, 2;
  1, 1, 0, 1;
  1, 0, 1, 1;
  1, 0, 0, 0;
  0, 1, 1, 1;
  0, 1, 0, 0;
  0, 0, 1, 0;
  0, 0, 0, -1;
  0, 0, 0, 1]

def intermediate : Matrix (Fin 17) (Fin 4) ℤ :=
  !![0, 0, 0, 0;
  42821004257, 42891653135, -123690478690, -1563233185;
  42846871930, -123717893799, 42898695755, -1570275805;
  85667876187, -80826240664, -80791782935, -3133508990;
  -123682934738, 42852798563, 42833973510, -1576202438;
  -80861930481, 85744451698, -80856505180, -3139435623;
  -80836062808, -80865095236, 85732669265, -3146478243;
  -38015058551, -37973442101, -37957809425, -4709711428;
  41975684788, 41939994971, 41931404915, -827117247;
  84796689045, 84831648106, -81759073775, -2390350432;
  84822556718, -81777898828, 84830100670, -2397393052;
  127643560975, -38886245693, -38860378020, -3960626237;
  -81707249950, 84792793534, 84765378425, -2403319685;
  -38886245693, 127684446669, -38925100265, -3966552870;
  -38860378020, -38925100265, 127664074180, -3973595490;
  3960626237, 3966552870, 3973595490, -5536828675;
  -3960626237, -3966552870, -3973595490, 5536828675]

def expanded : Matrix (Fin 17) (Fin 17) ℤ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 125253711875, -41328419950, 83925291925, -41257771072, 83995940803, -82586191022, 42667520853, -41104287668, 84149424207, -82432707618, 42821004257, -82362058740, 42891653135, -123690478690, 1563233185, -1563233185;
  0, -41328419950, 125288169604, 83959749654, -41276596125, -82605016075, 84011573479, 42683153529, -41112877724, -82441297674, 84175291880, 42846871930, -82389473849, -123717893799, 42898695755, 1570275805, -1570275805;
  0, 83925291925, 83959749654, 167885041579, -82534367197, 1390924728, 1425382457, 85350674382, -82217165392, 1708126533, 1742584262, 85667876187, -164751532589, -80826240664, -80791782935, 3133508990, -3133508990;
  0, -41257771072, -41276596125, -82534367197, 125259137176, 84001366104, 83982541051, 42724769979, -41148567541, -82406338613, -82425163666, -123682934738, 84110569635, 42852798563, 42833973510, 1576202438, -1576202438;
  0, 83995940803, -82605016075, 1390924728, 84001366104, 167997306907, 1396350029, 85392290832, -82252855209, 1743085594, -164857871284, -80861930481, 1748510895, 85744451698, -80856505180, 3139435623, -3139435623;
  0, -82586191022, 84011573479, 1425382457, 83982541051, 1396350029, 167994114530, 85407923508, -82261445265, -164847636287, 1750128214, -80836062808, 1721095786, -80865095236, 85732669265, 3146478243, -3146478243;
  0, 42667520853, 42683153529, 85350674382, 42724769979, 85392290832, 85407923508, 128075444361, -123365732933, -80698212080, -80682579404, -38015058551, -80640962954, -37973442101, -37957809425, 4709711428, -4709711428;
  0, -41104287668, -41112877724, -82217165392, -41148567541, -82252855209, -82261445265, -123365732933, 124192850180, 83088562512, 83079972456, 41975684788, 83044282639, 41939994971, 41931404915, 827117247, -827117247;
  0, 84149424207, -82441297674, 1708126533, -82406338613, 1743085594, -164847636287, -80698212080, 83088562512, 167237986719, 647264838, 84796689045, 682223899, 84831648106, -81759073775, 2390350432, -2390350432;
  0, -82432707618, 84175291880, 1742584262, -82425163666, -164857871284, 1750128214, -80682579404, 83079972456, 647264838, 167255264336, 84822556718, 654808790, -81777898828, 84830100670, 2397393052, -2397393052;
  0, 42821004257, 42846871930, 85667876187, -123682934738, -80861930481, -80836062808, -38015058551, 41975684788, 84796689045, 84822556718, 127643560975, -81707249950, -38886245693, -38860378020, 3960626237, -3960626237;
  0, -82362058740, -82389473849, -164751532589, 84110569635, 1748510895, 1721095786, -80640962954, 83044282639, 682223899, 654808790, -81707249950, 167154852274, 84792793534, 84765378425, 2403319685, -2403319685;
  0, 42891653135, -123717893799, -80826240664, 42852798563, 85744451698, -80865095236, -37973442101, 41939994971, 84831648106, -81777898828, -38886245693, 84792793534, 127684446669, -38925100265, 3966552870, -3966552870;
  0, -123690478690, 42898695755, -80791782935, 42833973510, -80856505180, 85732669265, -37957809425, 41931404915, -81759073775, 84830100670, -38860378020, 84765378425, -38925100265, 127664074180, 3973595490, -3973595490;
  0, 1563233185, 1570275805, 3133508990, 1576202438, 3139435623, 3146478243, 4709711428, 827117247, 2390350432, 2397393052, 3960626237, 2403319685, 3966552870, 3973595490, 5536828675, -5536828675;
  0, -1563233185, -1570275805, -3133508990, -1576202438, -3139435623, -3146478243, -4709711428, -827117247, -2390350432, -2397393052, -3960626237, -2403319685, -3966552870, -3973595490, -5536828675, 5536828675]

theorem basisRow00 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow12 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 12 j = ((basisInt 12 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow13 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 13 j = ((basisInt 13 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow14 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 14 j = ((basisInt 14 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow15 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 15 j = ((basisInt 15 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow16 : ∀ j : Fin 4,
    Flag7Data.Block07.basis 16 j = ((basisInt 16 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block07.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 11 j = intermediate 11 j := by decide +kernel
theorem productRow12 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 12 j = intermediate 12 j := by decide +kernel
theorem productRow13 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 13 j = intermediate 13 j := by decide +kernel
theorem productRow14 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 14 j = intermediate 14 j := by decide +kernel
theorem productRow15 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 15 j = intermediate 15 j := by decide +kernel
theorem productRow16 : ∀ j : Fin 4,
    (basisInt * Flag7Data.Block07.numerator) 16 j = intermediate 16 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block07.numerator = intermediate := by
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

theorem expansionRow00 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel
theorem expansionRow12 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 12 j = expanded 12 j := by decide +kernel
theorem expansionRow13 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 13 j = expanded 13 j := by decide +kernel
theorem expansionRow14 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 14 j = expanded 14 j := by decide +kernel
theorem expansionRow15 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 15 j = expanded 15 j := by decide +kernel
theorem expansionRow16 : ∀ j : Fin 17,
    (intermediate * basisIntᵀ) 16 j = expanded 16 j := by decide +kernel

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

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block07.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block07.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block07.numerator expanded Flag7Data.Block07.basis
    Flag7Data.Block07.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block07
