import Submission.Flag7SubsetTarget
import Submission.Flag7Effective.Block00
import Submission.Flag7Effective.Block01
import Submission.Flag7Effective.Block02
import Submission.Flag7Effective.Block03
import Submission.Flag7Effective.Block04
import Submission.Flag7Effective.Block05
import Submission.Flag7Effective.Block06
import Submission.Flag7Effective.Block07
import Submission.Flag7Effective.Block08
import Submission.Flag7Effective.Block09
import Submission.Flag7Effective.Block10
import Submission.Flag7Effective.Block11
import Submission.Flag7Effective.Block12
import Submission.Flag7Effective.Block13
import Submission.Flag7Effective.Block14
import Submission.Flag7Effective.Block15
import Submission.Flag7Effective.Block16

set_option Elab.async false

/-!
# Integer lookup form of the entire seven-point SOS certificate

All 17 dense rational products have been checked in the imported modules.
Here they are contracted to one integer lookup per active flag pair and
combined over a positive common denominator. Every identity applies to an
arbitrary configuration, without any graph or sampling hypothesis.
-/
namespace FiniteFlagAlgebra.Flag7EffectiveBlocks
open Finset FiniteFlagAlgebra.Flag7 FiniteFlagAlgebra.Flag7Flags
open FiniteFlagAlgebra.Flag7Sparse FiniteFlagAlgebra.Flag7Effective
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def commonDenominator : ℤ := 67865029480302348558643529561737917804204486561479237224002969600000000000

theorem commonDenominator_pos : (0 : ℚ) < (commonDenominator : ℚ) := by
  norm_num [commonDenominator]

/-- Selected integer entry of expanded block 0. -/
def entry00 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block00.expanded
    (doubleIndex 0 (D.pull (firstFlagIndex (canonicalPositions 3 2 0))))
    (doubleIndex 0 (D.pull (secondFlagIndex (canonicalPositions 3 2 0))))

def scale00 : ℤ := 13

theorem scale00_ratio : (scale00 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block00.denominator := by
  norm_num [scale00, commonDenominator, Flag7Data.Block00.denominator]

/-- The unnormalized integral contribution of block 0. -/
def term00 (D : Configuration (Fin 7) Unit) : ℤ := scale00 * entry00 D

theorem block00_integer (D : Configuration (Fin 7) Unit) :
    block00.coefficient D =
      symmetrize (fun H => ((term00 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block00_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block00.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block00.expanded i j)]
  change ((entry00 H : ℤ) : ℚ) / Flag7Data.Block00.denominator = _
  have h := scale00_ratio
  unfold term00
  push_cast
  calc
    ((entry00 H : ℤ) : ℚ) / Flag7Data.Block00.denominator =
        (1 / Flag7Data.Block00.denominator) * (entry00 H : ℚ) := by ring
    _ = ((scale00 : ℚ) / (commonDenominator : ℚ)) * (entry00 H : ℚ) := by rw [h]
    _ = ((scale00 : ℚ) * (entry00 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 1. -/
def entry01 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block01.expanded
    (doubleIndex 2 (D.pull (firstFlagIndex (canonicalPositions 3 2 0))))
    (doubleIndex 2 (D.pull (secondFlagIndex (canonicalPositions 3 2 0))))

def scale01 : ℤ := 936

theorem scale01_ratio : (scale01 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block01.denominator := by
  norm_num [scale01, commonDenominator, Flag7Data.Block01.denominator]

/-- The unnormalized integral contribution of block 1. -/
def term01 (D : Configuration (Fin 7) Unit) : ℤ := scale01 * entry01 D

theorem block01_integer (D : Configuration (Fin 7) Unit) :
    block01.coefficient D =
      symmetrize (fun H => ((term01 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block01_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block01.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block01.expanded i j)]
  change ((entry01 H : ℤ) : ℚ) / Flag7Data.Block01.denominator = _
  have h := scale01_ratio
  unfold term01
  push_cast
  calc
    ((entry01 H : ℤ) : ℚ) / Flag7Data.Block01.denominator =
        (1 / Flag7Data.Block01.denominator) * (entry01 H : ℚ) := by ring
    _ = ((scale01 : ℚ) / (commonDenominator : ℚ)) * (entry01 H : ℚ) := by rw [h]
    _ = ((scale01 : ℚ) * (entry01 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 2. -/
def entry02 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block02.expanded
    (doubleIndex 6 (D.pull (firstFlagIndex (canonicalPositions 3 2 0))))
    (doubleIndex 6 (D.pull (secondFlagIndex (canonicalPositions 3 2 0))))

def scale02 : ℤ := 3

theorem scale02_ratio : (scale02 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block02.denominator := by
  norm_num [scale02, commonDenominator, Flag7Data.Block02.denominator]

/-- The unnormalized integral contribution of block 2. -/
def term02 (D : Configuration (Fin 7) Unit) : ℤ := scale02 * entry02 D

theorem block02_integer (D : Configuration (Fin 7) Unit) :
    block02.coefficient D =
      symmetrize (fun H => ((term02 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block02_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block02.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block02.expanded i j)]
  change ((entry02 H : ℤ) : ℚ) / Flag7Data.Block02.denominator = _
  have h := scale02_ratio
  unfold term02
  push_cast
  calc
    ((entry02 H : ℤ) : ℚ) / Flag7Data.Block02.denominator =
        (1 / Flag7Data.Block02.denominator) * (entry02 H : ℚ) := by ring
    _ = ((scale02 : ℚ) / (commonDenominator : ℚ)) * (entry02 H : ℚ) := by rw [h]
    _ = ((scale02 : ℚ) * (entry02 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 3. -/
def entry03 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block03.expanded
    (singleIndex 0 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 0 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale03 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale03_ratio : (scale03 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block03.denominator := by
  norm_num [scale03, commonDenominator, Flag7Data.Block03.denominator]

/-- The unnormalized integral contribution of block 3. -/
def term03 (D : Configuration (Fin 7) Unit) : ℤ := scale03 * entry03 D

theorem block03_integer (D : Configuration (Fin 7) Unit) :
    block03.coefficient D =
      symmetrize (fun H => ((term03 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block03_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block03.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block03.expanded i j)]
  change ((entry03 H : ℤ) : ℚ) / Flag7Data.Block03.denominator = _
  have h := scale03_ratio
  unfold term03
  push_cast
  calc
    ((entry03 H : ℤ) : ℚ) / Flag7Data.Block03.denominator =
        (1 / Flag7Data.Block03.denominator) * (entry03 H : ℚ) := by ring
    _ = ((scale03 : ℚ) / (commonDenominator : ℚ)) * (entry03 H : ℚ) := by rw [h]
    _ = ((scale03 : ℚ) * (entry03 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 4. -/
def entry04 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block04.expanded
    (singleIndex 8 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 8 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale04 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale04_ratio : (scale04 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block04.denominator := by
  norm_num [scale04, commonDenominator, Flag7Data.Block04.denominator]

/-- The unnormalized integral contribution of block 4. -/
def term04 (D : Configuration (Fin 7) Unit) : ℤ := scale04 * entry04 D

theorem block04_integer (D : Configuration (Fin 7) Unit) :
    block04.coefficient D =
      symmetrize (fun H => ((term04 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block04_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block04.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block04.expanded i j)]
  change ((entry04 H : ℤ) : ℚ) / Flag7Data.Block04.denominator = _
  have h := scale04_ratio
  unfold term04
  push_cast
  calc
    ((entry04 H : ℤ) : ℚ) / Flag7Data.Block04.denominator =
        (1 / Flag7Data.Block04.denominator) * (entry04 H : ℚ) := by ring
    _ = ((scale04 : ℚ) / (commonDenominator : ℚ)) * (entry04 H : ℚ) := by rw [h]
    _ = ((scale04 : ℚ) * (entry04 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 5. -/
def entry05 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block05.expanded
    (singleIndex 72 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 72 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale05 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale05_ratio : (scale05 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block05.denominator := by
  norm_num [scale05, commonDenominator, Flag7Data.Block05.denominator]

/-- The unnormalized integral contribution of block 5. -/
def term05 (D : Configuration (Fin 7) Unit) : ℤ := scale05 * entry05 D

theorem block05_integer (D : Configuration (Fin 7) Unit) :
    block05.coefficient D =
      symmetrize (fun H => ((term05 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block05_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block05.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block05.expanded i j)]
  change ((entry05 H : ℤ) : ℚ) / Flag7Data.Block05.denominator = _
  have h := scale05_ratio
  unfold term05
  push_cast
  calc
    ((entry05 H : ℤ) : ℚ) / Flag7Data.Block05.denominator =
        (1 / Flag7Data.Block05.denominator) * (entry05 H : ℚ) := by ring
    _ = ((scale05 : ℚ) / (commonDenominator : ℚ)) * (entry05 H : ℚ) := by rw [h]
    _ = ((scale05 : ℚ) * (entry05 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 6. -/
def entry06 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block06.expanded
    (singleIndex 328 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 328 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale06 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale06_ratio : (scale06 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block06.denominator := by
  norm_num [scale06, commonDenominator, Flag7Data.Block06.denominator]

/-- The unnormalized integral contribution of block 6. -/
def term06 (D : Configuration (Fin 7) Unit) : ℤ := scale06 * entry06 D

theorem block06_integer (D : Configuration (Fin 7) Unit) :
    block06.coefficient D =
      symmetrize (fun H => ((term06 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block06_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block06.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block06.expanded i j)]
  change ((entry06 H : ℤ) : ℚ) / Flag7Data.Block06.denominator = _
  have h := scale06_ratio
  unfold term06
  push_cast
  calc
    ((entry06 H : ℤ) : ℚ) / Flag7Data.Block06.denominator =
        (1 / Flag7Data.Block06.denominator) * (entry06 H : ℚ) := by ring
    _ = ((scale06 : ℚ) / (commonDenominator : ℚ)) * (entry06 H : ℚ) := by rw [h]
    _ = ((scale06 : ℚ) * (entry06 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 7. -/
def entry07 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block07.expanded
    (singleIndex 840 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 840 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale07 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale07_ratio : (scale07 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block07.denominator := by
  norm_num [scale07, commonDenominator, Flag7Data.Block07.denominator]

/-- The unnormalized integral contribution of block 7. -/
def term07 (D : Configuration (Fin 7) Unit) : ℤ := scale07 * entry07 D

theorem block07_integer (D : Configuration (Fin 7) Unit) :
    block07.coefficient D =
      symmetrize (fun H => ((term07 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block07_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block07.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block07.expanded i j)]
  change ((entry07 H : ℤ) : ℚ) / Flag7Data.Block07.denominator = _
  have h := scale07_ratio
  unfold term07
  push_cast
  calc
    ((entry07 H : ℤ) : ℚ) / Flag7Data.Block07.denominator =
        (1 / Flag7Data.Block07.denominator) * (entry07 H : ℚ) := by ring
    _ = ((scale07 : ℚ) / (commonDenominator : ℚ)) * (entry07 H : ℚ) := by rw [h]
    _ = ((scale07 : ℚ) * (entry07 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 8. -/
def entry08 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block08.expanded
    (singleIndex 68 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 68 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale08 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale08_ratio : (scale08 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block08.denominator := by
  norm_num [scale08, commonDenominator, Flag7Data.Block08.denominator]

/-- The unnormalized integral contribution of block 8. -/
def term08 (D : Configuration (Fin 7) Unit) : ℤ := scale08 * entry08 D

theorem block08_integer (D : Configuration (Fin 7) Unit) :
    block08.coefficient D =
      symmetrize (fun H => ((term08 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block08_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block08.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block08.expanded i j)]
  change ((entry08 H : ℤ) : ℚ) / Flag7Data.Block08.denominator = _
  have h := scale08_ratio
  unfold term08
  push_cast
  calc
    ((entry08 H : ℤ) : ℚ) / Flag7Data.Block08.denominator =
        (1 / Flag7Data.Block08.denominator) * (entry08 H : ℚ) := by ring
    _ = ((scale08 : ℚ) / (commonDenominator : ℚ)) * (entry08 H : ℚ) := by rw [h]
    _ = ((scale08 : ℚ) * (entry08 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 9. -/
def entry09 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block09.expanded
    (singleIndex 76 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 76 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale09 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale09_ratio : (scale09 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block09.denominator := by
  norm_num [scale09, commonDenominator, Flag7Data.Block09.denominator]

/-- The unnormalized integral contribution of block 9. -/
def term09 (D : Configuration (Fin 7) Unit) : ℤ := scale09 * entry09 D

theorem block09_integer (D : Configuration (Fin 7) Unit) :
    block09.coefficient D =
      symmetrize (fun H => ((term09 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block09_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block09.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block09.expanded i j)]
  change ((entry09 H : ℤ) : ℚ) / Flag7Data.Block09.denominator = _
  have h := scale09_ratio
  unfold term09
  push_cast
  calc
    ((entry09 H : ℤ) : ℚ) / Flag7Data.Block09.denominator =
        (1 / Flag7Data.Block09.denominator) * (entry09 H : ℚ) := by ring
    _ = ((scale09 : ℚ) / (commonDenominator : ℚ)) * (entry09 H : ℚ) := by rw [h]
    _ = ((scale09 : ℚ) * (entry09 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 10. -/
def entry10 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block10.expanded
    (singleIndex 324 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 324 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale10 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale10_ratio : (scale10 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block10.denominator := by
  norm_num [scale10, commonDenominator, Flag7Data.Block10.denominator]

/-- The unnormalized integral contribution of block 10. -/
def term10 (D : Configuration (Fin 7) Unit) : ℤ := scale10 * entry10 D

theorem block10_integer (D : Configuration (Fin 7) Unit) :
    block10.coefficient D =
      symmetrize (fun H => ((term10 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block10_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block10.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block10.expanded i j)]
  change ((entry10 H : ℤ) : ℚ) / Flag7Data.Block10.denominator = _
  have h := scale10_ratio
  unfold term10
  push_cast
  calc
    ((entry10 H : ℤ) : ℚ) / Flag7Data.Block10.denominator =
        (1 / Flag7Data.Block10.denominator) * (entry10 H : ℚ) := by ring
    _ = ((scale10 : ℚ) / (commonDenominator : ℚ)) * (entry10 H : ℚ) := by rw [h]
    _ = ((scale10 : ℚ) * (entry10 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 11. -/
def entry11 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block11.expanded
    (singleIndex 332 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 332 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale11 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale11_ratio : (scale11 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block11.denominator := by
  norm_num [scale11, commonDenominator, Flag7Data.Block11.denominator]

/-- The unnormalized integral contribution of block 11. -/
def term11 (D : Configuration (Fin 7) Unit) : ℤ := scale11 * entry11 D

theorem block11_integer (D : Configuration (Fin 7) Unit) :
    block11.coefficient D =
      symmetrize (fun H => ((term11 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block11_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block11.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block11.expanded i j)]
  change ((entry11 H : ℤ) : ℚ) / Flag7Data.Block11.denominator = _
  have h := scale11_ratio
  unfold term11
  push_cast
  calc
    ((entry11 H : ℤ) : ℚ) / Flag7Data.Block11.denominator =
        (1 / Flag7Data.Block11.denominator) * (entry11 H : ℚ) := by ring
    _ = ((scale11 : ℚ) / (commonDenominator : ℚ)) * (entry11 H : ℚ) := by rw [h]
    _ = ((scale11 : ℚ) * (entry11 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 12. -/
def entry12 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block12.expanded
    (singleIndex 108 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 108 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale12 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale12_ratio : (scale12 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block12.denominator := by
  norm_num [scale12, commonDenominator, Flag7Data.Block12.denominator]

/-- The unnormalized integral contribution of block 12. -/
def term12 (D : Configuration (Fin 7) Unit) : ℤ := scale12 * entry12 D

theorem block12_integer (D : Configuration (Fin 7) Unit) :
    block12.coefficient D =
      symmetrize (fun H => ((term12 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block12_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block12.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block12.expanded i j)]
  change ((entry12 H : ℤ) : ℚ) / Flag7Data.Block12.denominator = _
  have h := scale12_ratio
  unfold term12
  push_cast
  calc
    ((entry12 H : ℤ) : ℚ) / Flag7Data.Block12.denominator =
        (1 / Flag7Data.Block12.denominator) * (entry12 H : ℚ) := by ring
    _ = ((scale12 : ℚ) / (commonDenominator : ℚ)) * (entry12 H : ℚ) := by rw [h]
    _ = ((scale12 : ℚ) * (entry12 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 13. -/
def entry13 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block13.expanded
    (singleIndex 364 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 364 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale13 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale13_ratio : (scale13 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block13.denominator := by
  norm_num [scale13, commonDenominator, Flag7Data.Block13.denominator]

/-- The unnormalized integral contribution of block 13. -/
def term13 (D : Configuration (Fin 7) Unit) : ℤ := scale13 * entry13 D

theorem block13_integer (D : Configuration (Fin 7) Unit) :
    block13.coefficient D =
      symmetrize (fun H => ((term13 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block13_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block13.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block13.expanded i j)]
  change ((entry13 H : ℤ) : ℚ) / Flag7Data.Block13.denominator = _
  have h := scale13_ratio
  unfold term13
  push_cast
  calc
    ((entry13 H : ℤ) : ℚ) / Flag7Data.Block13.denominator =
        (1 / Flag7Data.Block13.denominator) * (entry13 H : ℚ) := by ring
    _ = ((scale13 : ℚ) / (commonDenominator : ℚ)) * (entry13 H : ℚ) := by rw [h]
    _ = ((scale13 : ℚ) * (entry13 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 14. -/
def entry14 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block14.expanded
    (singleIndex 492 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 492 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale14 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale14_ratio : (scale14 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block14.denominator := by
  norm_num [scale14, commonDenominator, Flag7Data.Block14.denominator]

/-- The unnormalized integral contribution of block 14. -/
def term14 (D : Configuration (Fin 7) Unit) : ℤ := scale14 * entry14 D

theorem block14_integer (D : Configuration (Fin 7) Unit) :
    block14.coefficient D =
      symmetrize (fun H => ((term14 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block14_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block14.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block14.expanded i j)]
  change ((entry14 H : ℤ) : ℚ) / Flag7Data.Block14.denominator = _
  have h := scale14_ratio
  unfold term14
  push_cast
  calc
    ((entry14 H : ℤ) : ℚ) / Flag7Data.Block14.denominator =
        (1 / Flag7Data.Block14.denominator) * (entry14 H : ℚ) := by ring
    _ = ((scale14 : ℚ) / (commonDenominator : ℚ)) * (entry14 H : ℚ) := by rw [h]
    _ = ((scale14 : ℚ) * (entry14 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 15. -/
def entry15 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block15.expanded
    (singleIndex 106 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 106 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale15 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale15_ratio : (scale15 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block15.denominator := by
  norm_num [scale15, commonDenominator, Flag7Data.Block15.denominator]

/-- The unnormalized integral contribution of block 15. -/
def term15 (D : Configuration (Fin 7) Unit) : ℤ := scale15 * entry15 D

theorem block15_integer (D : Configuration (Fin 7) Unit) :
    block15.coefficient D =
      symmetrize (fun H => ((term15 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block15_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block15.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block15.expanded i j)]
  change ((entry15 H : ℤ) : ℚ) / Flag7Data.Block15.denominator = _
  have h := scale15_ratio
  unfold term15
  push_cast
  calc
    ((entry15 H : ℤ) : ℚ) / Flag7Data.Block15.denominator =
        (1 / Flag7Data.Block15.denominator) * (entry15 H : ℚ) := by ring
    _ = ((scale15 : ℚ) / (commonDenominator : ℚ)) * (entry15 H : ℚ) := by rw [h]
    _ = ((scale15 : ℚ) * (entry15 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- Selected integer entry of expanded block 16. -/
def entry16 (D : Configuration (Fin 7) Unit) : ℤ :=
  optionEntry Flag7Effective.Block16.expanded
    (singleIndex 358 (D.pull (firstFlagIndex (canonicalPositions 5 1 0))))
    (singleIndex 358 (D.pull (secondFlagIndex (canonicalPositions 5 1 0))))

def scale16 : ℤ := 678650294803023485586435295617379178042044865614792372240029696

theorem scale16_ratio : (scale16 : ℚ) / (commonDenominator : ℚ) =
    1 / Flag7Data.Block16.denominator := by
  norm_num [scale16, commonDenominator, Flag7Data.Block16.denominator]

/-- The unnormalized integral contribution of block 16. -/
def term16 (D : Configuration (Fin 7) Unit) : ℤ := scale16 * entry16 D

theorem block16_integer (D : Configuration (Fin 7) Unit) :
    block16.coefficient D =
      symmetrize (fun H => ((term16 H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  rw [block16_sparse]
  apply congrArg (fun f => symmetrize f D)
  funext H
  rw [Flag7Effective.Block16.matrix_equal]
  rw [optionEntry_cast_div (fun i j => Flag7Effective.Block16.expanded i j)]
  change ((entry16 H : ℤ) : ℚ) / Flag7Data.Block16.denominator = _
  have h := scale16_ratio
  unfold term16
  push_cast
  calc
    ((entry16 H : ℤ) : ℚ) / Flag7Data.Block16.denominator =
        (1 / Flag7Data.Block16.denominator) * (entry16 H : ℚ) := by ring
    _ = ((scale16 : ℚ) / (commonDenominator : ℚ)) * (entry16 H : ℚ) := by rw [h]
    _ = ((scale16 : ℚ) * (entry16 H : ℚ)) / (commonDenominator : ℚ) := by ring

/-- The 17 exact integer contributions, indexed as the original blocks. -/
def terms : Fin 17 → Configuration (Fin 7) Unit → ℤ :=
  ![term00, term01, term02, term03, term04, term05, term06, term07, term08, term09, term10, term11, term12, term13, term14, term15, term16]

def totalNumerator (D : Configuration (Fin 7) Unit) : ℤ := ∑ b, terms b D

/-- Every block agrees with its integer lookup. -/
theorem block_integer (b : Fin 17) (D : Configuration (Fin 7) Unit) :
    (blocks b).coefficient D =
      symmetrize (fun H => ((terms b H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  fin_cases b
  · exact block00_integer D
  · exact block01_integer D
  · exact block02_integer D
  · exact block03_integer D
  · exact block04_integer D
  · exact block05_integer D
  · exact block06_integer D
  · exact block07_integer D
  · exact block08_integer D
  · exact block09_integer D
  · exact block10_integer D
  · exact block11_integer D
  · exact block12_integer D
  · exact block13_integer D
  · exact block14_integer D
  · exact block15_integer D
  · exact block16_integer D

/-- Exact common-denominator identity for the whole SOS, obtained solely
from the kernel-verified products and flag contractions. -/
theorem total_integer (D : Configuration (Fin 7) Unit) :
    (∑ b, (blocks b).coefficient D) =
      symmetrize (fun H => ((totalNumerator H : ℤ) : ℚ) / (commonDenominator : ℚ)) D := by
  simp_rw [block_integer]
  unfold symmetrize totalNumerator
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply congrArg (fun x : ℚ => (Fintype.card (Equiv.Perm (Fin 7)) : ℚ)⁻¹ * x)
  apply Finset.sum_congr rfl
  intro σ hσ
  dsimp only
  rw [Int.cast_sum, Finset.sum_div]

end FiniteFlagAlgebra.Flag7EffectiveBlocks
