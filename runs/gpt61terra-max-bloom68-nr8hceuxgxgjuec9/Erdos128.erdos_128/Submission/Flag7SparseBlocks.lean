import Submission.Flag7Sparse

set_option Elab.async false

/-!
# One-hot reductions for all 17 exact flag blocks

Every catalog is checked for its exact length and absence of duplicates. Each
original double sum over flags is proved equal to one matrix lookup per
permutation, even on graphs with triangles or repeated sample vertices.
-/
namespace FiniteFlagAlgebra.Flag7
open Finset FiniteFlagAlgebra.Flag7Flags FiniteFlagAlgebra.Flag7Sparse FiniteFlagAlgebra.Flag7Data
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem catalog00_length : (doubleCatalog 0).length = 50 := by decide +kernel

theorem catalog00_nodup : (doubleCatalog 0).Nodup := by decide +kernel

/-- Exact single-entry form of block 0. -/
theorem block00_sparse (D : Configuration (Fin 7) Unit) :
    block00.coefficient D = symmetrize (fun H =>
      optionEntry Block00.matrix
        (doubleIndex 0 (H.pull (firstFlagIndex (canonicalPositions 3 2 0))))
        (doubleIndex 0 (H.pull (secondFlagIndex (canonicalPositions 3 2 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 3 2 0) (doubleFlag 0) Block00.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 3 2 0)
    (doubleFlag 0) (fun i j => Block00.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [doubleFlag_as_onehot 0 50 catalog00_length catalog00_nodup]
  exact onehot_contraction _ _ _

theorem catalog01_length : (doubleCatalog 2).length = 32 := by decide +kernel

theorem catalog01_nodup : (doubleCatalog 2).Nodup := by decide +kernel

/-- Exact single-entry form of block 1. -/
theorem block01_sparse (D : Configuration (Fin 7) Unit) :
    block01.coefficient D = symmetrize (fun H =>
      optionEntry Block01.matrix
        (doubleIndex 2 (H.pull (firstFlagIndex (canonicalPositions 3 2 0))))
        (doubleIndex 2 (H.pull (secondFlagIndex (canonicalPositions 3 2 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 3 2 0) (doubleFlag 2) Block01.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 3 2 0)
    (doubleFlag 2) (fun i j => Block01.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [doubleFlag_as_onehot 2 32 catalog01_length catalog01_nodup]
  exact onehot_contraction _ _ _

theorem catalog02_length : (doubleCatalog 6).length = 24 := by decide +kernel

theorem catalog02_nodup : (doubleCatalog 6).Nodup := by decide +kernel

/-- Exact single-entry form of block 2. -/
theorem block02_sparse (D : Configuration (Fin 7) Unit) :
    block02.coefficient D = symmetrize (fun H =>
      optionEntry Block02.matrix
        (doubleIndex 6 (H.pull (firstFlagIndex (canonicalPositions 3 2 0))))
        (doubleIndex 6 (H.pull (secondFlagIndex (canonicalPositions 3 2 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 3 2 0) (doubleFlag 6) Block02.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 3 2 0)
    (doubleFlag 6) (fun i j => Block02.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [doubleFlag_as_onehot 6 24 catalog02_length catalog02_nodup]
  exact onehot_contraction _ _ _

theorem catalog03_length : (singleCatalog 5 0).length = 32 := by decide +kernel

theorem catalog03_nodup : (singleCatalog 5 0).Nodup := by decide +kernel

/-- Exact single-entry form of block 3. -/
theorem block03_sparse (D : Configuration (Fin 7) Unit) :
    block03.coefficient D = symmetrize (fun H =>
      optionEntry Block03.matrix
        (singleIndex 0 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 0 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 0) Block03.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 0) (fun i j => Block03.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 0 32 catalog03_length catalog03_nodup]
  exact onehot_contraction _ _ _

theorem catalog04_length : (singleCatalog 5 8).length = 24 := by decide +kernel

theorem catalog04_nodup : (singleCatalog 5 8).Nodup := by decide +kernel

/-- Exact single-entry form of block 4. -/
theorem block04_sparse (D : Configuration (Fin 7) Unit) :
    block04.coefficient D = symmetrize (fun H =>
      optionEntry Block04.matrix
        (singleIndex 8 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 8 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 8) Block04.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 8) (fun i j => Block04.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 8 24 catalog04_length catalog04_nodup]
  exact onehot_contraction _ _ _

theorem catalog05_length : (singleCatalog 5 72).length = 20 := by decide +kernel

theorem catalog05_nodup : (singleCatalog 5 72).Nodup := by decide +kernel

/-- Exact single-entry form of block 5. -/
theorem block05_sparse (D : Configuration (Fin 7) Unit) :
    block05.coefficient D = symmetrize (fun H =>
      optionEntry Block05.matrix
        (singleIndex 72 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 72 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 72) Block05.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 72) (fun i j => Block05.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 72 20 catalog05_length catalog05_nodup]
  exact onehot_contraction _ _ _

theorem catalog06_length : (singleCatalog 5 328).length = 18 := by decide +kernel

theorem catalog06_nodup : (singleCatalog 5 328).Nodup := by decide +kernel

/-- Exact single-entry form of block 6. -/
theorem block06_sparse (D : Configuration (Fin 7) Unit) :
    block06.coefficient D = symmetrize (fun H =>
      optionEntry Block06.matrix
        (singleIndex 328 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 328 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 328) Block06.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 328) (fun i j => Block06.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 328 18 catalog06_length catalog06_nodup]
  exact onehot_contraction _ _ _

theorem catalog07_length : (singleCatalog 5 840).length = 17 := by decide +kernel

theorem catalog07_nodup : (singleCatalog 5 840).Nodup := by decide +kernel

/-- Exact single-entry form of block 7. -/
theorem block07_sparse (D : Configuration (Fin 7) Unit) :
    block07.coefficient D = symmetrize (fun H =>
      optionEntry Block07.matrix
        (singleIndex 840 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 840 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 840) Block07.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 840) (fun i j => Block07.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 840 17 catalog07_length catalog07_nodup]
  exact onehot_contraction _ _ _

theorem catalog08_length : (singleCatalog 5 68).length = 18 := by decide +kernel

theorem catalog08_nodup : (singleCatalog 5 68).Nodup := by decide +kernel

/-- Exact single-entry form of block 8. -/
theorem block08_sparse (D : Configuration (Fin 7) Unit) :
    block08.coefficient D = symmetrize (fun H =>
      optionEntry Block08.matrix
        (singleIndex 68 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 68 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 68) Block08.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 68) (fun i j => Block08.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 68 18 catalog08_length catalog08_nodup]
  exact onehot_contraction _ _ _

theorem catalog09_length : (singleCatalog 5 76).length = 16 := by decide +kernel

theorem catalog09_nodup : (singleCatalog 5 76).Nodup := by decide +kernel

/-- Exact single-entry form of block 9. -/
theorem block09_sparse (D : Configuration (Fin 7) Unit) :
    block09.coefficient D = symmetrize (fun H =>
      optionEntry Block09.matrix
        (singleIndex 76 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 76 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 76) Block09.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 76) (fun i j => Block09.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 76 16 catalog09_length catalog09_nodup]
  exact onehot_contraction _ _ _

theorem catalog10_length : (singleCatalog 5 324).length = 15 := by decide +kernel

theorem catalog10_nodup : (singleCatalog 5 324).Nodup := by decide +kernel

/-- Exact single-entry form of block 10. -/
theorem block10_sparse (D : Configuration (Fin 7) Unit) :
    block10.coefficient D = symmetrize (fun H =>
      optionEntry Block10.matrix
        (singleIndex 324 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 324 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 324) Block10.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 324) (fun i j => Block10.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 324 15 catalog10_length catalog10_nodup]
  exact onehot_contraction _ _ _

theorem catalog11_length : (singleCatalog 5 332).length = 14 := by decide +kernel

theorem catalog11_nodup : (singleCatalog 5 332).Nodup := by decide +kernel

/-- Exact single-entry form of block 11. -/
theorem block11_sparse (D : Configuration (Fin 7) Unit) :
    block11.coefficient D = symmetrize (fun H =>
      optionEntry Block11.matrix
        (singleIndex 332 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 332 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 332) Block11.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 332) (fun i j => Block11.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 332 14 catalog11_length catalog11_nodup]
  exact onehot_contraction _ _ _

theorem catalog12_length : (singleCatalog 5 108).length = 14 := by decide +kernel

theorem catalog12_nodup : (singleCatalog 5 108).Nodup := by decide +kernel

/-- Exact single-entry form of block 12. -/
theorem block12_sparse (D : Configuration (Fin 7) Unit) :
    block12.coefficient D = symmetrize (fun H =>
      optionEntry Block12.matrix
        (singleIndex 108 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 108 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 108) Block12.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 108) (fun i j => Block12.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 108 14 catalog12_length catalog12_nodup]
  exact onehot_contraction _ _ _

theorem catalog13_length : (singleCatalog 5 364).length = 12 := by decide +kernel

theorem catalog13_nodup : (singleCatalog 5 364).Nodup := by decide +kernel

/-- Exact single-entry form of block 13. -/
theorem block13_sparse (D : Configuration (Fin 7) Unit) :
    block13.coefficient D = symmetrize (fun H =>
      optionEntry Block13.matrix
        (singleIndex 364 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 364 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 364) Block13.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 364) (fun i j => Block13.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 364 12 catalog13_length catalog13_nodup]
  exact onehot_contraction _ _ _

theorem catalog14_length : (singleCatalog 5 492).length = 11 := by decide +kernel

theorem catalog14_nodup : (singleCatalog 5 492).Nodup := by decide +kernel

/-- Exact single-entry form of block 14. -/
theorem block14_sparse (D : Configuration (Fin 7) Unit) :
    block14.coefficient D = symmetrize (fun H =>
      optionEntry Block14.matrix
        (singleIndex 492 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 492 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 492) Block14.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 492) (fun i j => Block14.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 492 11 catalog14_length catalog14_nodup]
  exact onehot_contraction _ _ _

theorem catalog15_length : (singleCatalog 5 106).length = 13 := by decide +kernel

theorem catalog15_nodup : (singleCatalog 5 106).Nodup := by decide +kernel

/-- Exact single-entry form of block 15. -/
theorem block15_sparse (D : Configuration (Fin 7) Unit) :
    block15.coefficient D = symmetrize (fun H =>
      optionEntry Block15.matrix
        (singleIndex 106 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 106 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 106) Block15.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 106) (fun i j => Block15.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 106 13 catalog15_length catalog15_nodup]
  exact onehot_contraction _ _ _

theorem catalog16_length : (singleCatalog 5 358).length = 11 := by decide +kernel

theorem catalog16_nodup : (singleCatalog 5 358).Nodup := by decide +kernel

/-- Exact single-entry form of block 16. -/
theorem block16_sparse (D : Configuration (Fin 7) Unit) :
    block16.coefficient D = symmetrize (fun H =>
      optionEntry Block16.matrix
        (singleIndex 358 (H.pull (firstFlagIndex (canonicalPositions 5 1 0))))
        (singleIndex 358 (H.pull (secondFlagIndex (canonicalPositions 5 1 0))))) D := by
  change matrixFlagCoefficient (canonicalPositions 5 1 0) (singleFlag 358) Block16.matrix D = _
  refine (matrixFlagCoefficient_as_symmetrized_bilinear (canonicalPositions 5 1 0)
    (singleFlag 358) (fun i j => Block16.matrix i j) D).trans ?_
  apply congrArg (fun f => symmetrize f D)
  funext H
  simp_rw [singleFlag_as_onehot 358 11 catalog16_length catalog16_nodup]
  exact onehot_contraction _ _ _

end FiniteFlagAlgebra.Flag7
