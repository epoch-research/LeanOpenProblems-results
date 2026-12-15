import Submission.Flag7EffectiveCore
import Submission.Flag7Effective.Block12

set_option Elab.async false

/-!
# Checked expanded matrix for certificate block 13

The tables are proposed integer products; the theorems below check every
entry in the Lean kernel and connect the result to the original rational SOS
matrix. Splitting by rows limits memory use.
-/
namespace FiniteFlagAlgebra.Flag7Effective.Block13
open Finset Matrix FiniteFlagAlgebra.Flag7PSD FiniteFlagAlgebra.Flag7Data
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def basisInt : Matrix (Fin 12) (Fin 10) ℤ :=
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

def intermediate : Matrix (Fin 12) (Fin 10) ℤ :=
  !![1130119, 1002630, -12925806, -1324170, -1451684, 2708741, -8253600, 1795358, -5729100, 3905541;
  411659508568, -255953864309, -104602412332, 307014636149, -360553198293, 51065667264, 5633406027, -98966938193, -56698995020, -51066605257;
  -255953864309, 411666775305, -106215901086, -362168705484, 305406419997, 49458354607, 5602763807, -100611844136, -55060554071, -49458645120;
  155666871206, 155672688720, -210842034447, -55151841641, -55145999839, 100509204079, 11250150878, -199578584306, -111784929504, -100525183882;
  -104602412332, -106215901086, 309755291470, 205098880236, 203485123304, 98893732380, -141092565188, 168635738933, 42192233971, -98879670837;
  307014636149, -362168705484, 205098880236, 512152054631, -157065631453, 149945031099, -135425344304, 69671346938, -14520370121, -149944166275;
  -360553198293, 305406419997, 203485123304, -157065631453, 508927819253, 148337474549, -135455862481, 68026296851, -12881809300, -148335962261;
  51065667264, 49458354607, 98893732380, 149945031099, 148337474549, 199436369194, -129826071945, -30953769273, -69579573255, -199412230745;
  5633406027, 5602763807, -141092565188, -135425344304, -135455862481, -129826071945, 360851603280, 219747106327, -231000935370, 129829750110;
  -98966938193, -100611844136, 168635738933, 69671346938, 68026296851, -30953769273, 219747106327, 388403619760, -188806056312, 30934790131;
  -56698995020, -55060554071, 42192233971, -14520370121, -12881809300, -69579573255, -231000935370, -188806056312, 300599360003, 69571199068;
  -51066605257, -49458645120, -98879670837, -149944166275, -148335962261, -199412230745, 129829750110, 30934790131, 69571199068, 199431425428]

def expanded : Matrix (Fin 12) (Fin 12) ℤ :=
  !![29589046, 1130119, 1002630, -2680540, -12925806, -1324170, -1451684, 2708741, -8253600, 1795358, -5729100, 3905541;
  1130119, 411659508568, -255953864309, 155666871206, -104602412332, 307014636149, -360553198293, 51065667264, 5633406027, -98966938193, -56698995020, -51066605257;
  1002630, -255953864309, 411666775305, 155672688720, -106215901086, -362168705484, 305406419997, 49458354607, 5602763807, -100611844136, -55060554071, -49458645120;
  -2680540, 155666871206, 155672688720, 311379493613, -210842034447, -55151841641, -55145999839, 100509204079, 11250150878, -199578584306, -111784929504, -100525183882;
  -12925806, -104602412332, -106215901086, -210842034447, 309755291470, 205098880236, 203485123304, 98893732380, -141092565188, 168635738933, 42192233971, -98879670837;
  -1324170, 307014636149, -362168705484, -55151841641, 205098880236, 512152054631, -157065631453, 149945031099, -135425344304, 69671346938, -14520370121, -149944166275;
  -1451684, -360553198293, 305406419997, -55145999839, 203485123304, -157065631453, 508927819253, 148337474549, -135455862481, 68026296851, -12881809300, -148335962261;
  2708741, 51065667264, 49458354607, 100509204079, 98893732380, 149945031099, 148337474549, 199436369194, -129826071945, -30953769273, -69579573255, -199412230745;
  -8253600, 5633406027, 5602763807, 11250150878, -141092565188, -135425344304, -135455862481, -129826071945, 360851603280, 219747106327, -231000935370, 129829750110;
  1795358, -98966938193, -100611844136, -199578584306, 168635738933, 69671346938, 68026296851, -30953769273, 219747106327, 388403619760, -188806056312, 30934790131;
  -5729100, -56698995020, -55060554071, -111784929504, 42192233971, -14520370121, -12881809300, -69579573255, -231000935370, -188806056312, 300599360003, 69571199068;
  3905541, -51066605257, -49458645120, -100525183882, -98879670837, -149944166275, -148335962261, -199412230745, 129829750110, 30934790131, 69571199068, 199431425428]

theorem basisRow00 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 0 j = ((basisInt 0 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow01 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 1 j = ((basisInt 1 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow02 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 2 j = ((basisInt 2 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow03 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 3 j = ((basisInt 3 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow04 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 4 j = ((basisInt 4 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow05 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 5 j = ((basisInt 5 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow06 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 6 j = ((basisInt 6 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow07 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 7 j = ((basisInt 7 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow08 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 8 j = ((basisInt 8 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow09 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 9 j = ((basisInt 9 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow10 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 10 j = ((basisInt 10 j : ℤ) : ℚ) := by decide +kernel
theorem basisRow11 : ∀ j : Fin 10,
    Flag7Data.Block13.basis 11 j = ((basisInt 11 j : ℤ) : ℚ) := by decide +kernel

theorem basis_equal : Flag7Data.Block13.basis = basisInt.map (fun z : ℤ => (z : ℚ)) := by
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

theorem productRow00 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 0 j = intermediate 0 j := by decide +kernel
theorem productRow01 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 1 j = intermediate 1 j := by decide +kernel
theorem productRow02 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 2 j = intermediate 2 j := by decide +kernel
theorem productRow03 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 3 j = intermediate 3 j := by decide +kernel
theorem productRow04 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 4 j = intermediate 4 j := by decide +kernel
theorem productRow05 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 5 j = intermediate 5 j := by decide +kernel
theorem productRow06 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 6 j = intermediate 6 j := by decide +kernel
theorem productRow07 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 7 j = intermediate 7 j := by decide +kernel
theorem productRow08 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 8 j = intermediate 8 j := by decide +kernel
theorem productRow09 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 9 j = intermediate 9 j := by decide +kernel
theorem productRow10 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 10 j = intermediate 10 j := by decide +kernel
theorem productRow11 : ∀ j : Fin 10,
    (basisInt * Flag7Data.Block13.numerator) 11 j = intermediate 11 j := by decide +kernel

theorem intermediate_equal : basisInt * Flag7Data.Block13.numerator = intermediate := by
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

theorem expansionRow00 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 0 j = expanded 0 j := by decide +kernel
theorem expansionRow01 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 1 j = expanded 1 j := by decide +kernel
theorem expansionRow02 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 2 j = expanded 2 j := by decide +kernel
theorem expansionRow03 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 3 j = expanded 3 j := by decide +kernel
theorem expansionRow04 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 4 j = expanded 4 j := by decide +kernel
theorem expansionRow05 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 5 j = expanded 5 j := by decide +kernel
theorem expansionRow06 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 6 j = expanded 6 j := by decide +kernel
theorem expansionRow07 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 7 j = expanded 7 j := by decide +kernel
theorem expansionRow08 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 8 j = expanded 8 j := by decide +kernel
theorem expansionRow09 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 9 j = expanded 9 j := by decide +kernel
theorem expansionRow10 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 10 j = expanded 10 j := by decide +kernel
theorem expansionRow11 : ∀ j : Fin 12,
    (intermediate * basisIntᵀ) 11 j = expanded 11 j := by decide +kernel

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

/-- Exact equality to the original certificate matrix, not a numerical fit. -/
theorem matrix_equal : Flag7Data.Block13.matrix =
    fun i j => ((expanded i j : ℤ) : ℚ) / Flag7Data.Block13.denominator := by
  apply expanded_matrix basisInt Flag7Data.Block13.numerator expanded Flag7Data.Block13.basis
    Flag7Data.Block13.denominator basis_equal
  rw [intermediate_equal, expansion_equal]

end FiniteFlagAlgebra.Flag7Effective.Block13
