import Submission.Flag7Flags
import Submission.Flag7Data.Block00
import Submission.Flag7Data.Block01
import Submission.Flag7Data.Block02
import Submission.Flag7Data.Block03
import Submission.Flag7Data.Block04
import Submission.Flag7Data.Block05
import Submission.Flag7Data.Block06
import Submission.Flag7Data.Block07
import Submission.Flag7Data.Block08
import Submission.Flag7Data.Block09
import Submission.Flag7Data.Block10
import Submission.Flag7Data.Block11
import Submission.Flag7Data.Block12
import Submission.Flag7Data.Block13
import Submission.Flag7Data.Block14
import Submission.Flag7Data.Block15
import Submission.Flag7Data.Block16

set_option Elab.async false

/-!
# The 17 exact rooted flag blocks of the 19/80 certificate

Each numerator, denominator, basis and congruence witness is a Lean constant.
The catalog rules in `Flag7Flags` regenerate the rows in certificate order.
All matrices are proved PSD for rational and real vectors. Thus their total
finite weighted graph density is nonnegative, even for repeated samples.
-/
namespace FiniteFlagAlgebra.Flag7
open Finset FiniteFlagAlgebra.Flag7Flags FiniteFlagAlgebra.Flag7Data
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All 17 catalogs have exactly the row dimensions of their stored bases. -/
theorem catalog_lengths :
    (doubleCatalog 0).length = 50 ∧
    (doubleCatalog 2).length = 32 ∧
    (doubleCatalog 6).length = 24 ∧
    (singleCatalog 5 0).length = 32 ∧
    (singleCatalog 5 8).length = 24 ∧
    (singleCatalog 5 72).length = 20 ∧
    (singleCatalog 5 328).length = 18 ∧
    (singleCatalog 5 840).length = 17 ∧
    (singleCatalog 5 68).length = 18 ∧
    (singleCatalog 5 76).length = 16 ∧
    (singleCatalog 5 324).length = 15 ∧
    (singleCatalog 5 332).length = 14 ∧
    (singleCatalog 5 108).length = 14 ∧
    (singleCatalog 5 364).length = 12 ∧
    (singleCatalog 5 492).length = 11 ∧
    (singleCatalog 5 106).length = 13 ∧
    (singleCatalog 5 358).length = 11 := by
  decide +kernel

/-- The exact certificate block with root type `0` and shape `3+2+2`. -/
def block00 : Block (Fin 7) Unit ℚ where
  roots := 3
  extension := 2
  padding := 0
  dimension := 50
  positions := canonicalPositions 3 2 0
  flags := doubleFlag 0
  matrix := Block00.matrix
  psd := Block00.matrix_psd

/-- The exact certificate block with root type `2` and shape `3+2+2`. -/
def block01 : Block (Fin 7) Unit ℚ where
  roots := 3
  extension := 2
  padding := 0
  dimension := 32
  positions := canonicalPositions 3 2 0
  flags := doubleFlag 2
  matrix := Block01.matrix
  psd := Block01.matrix_psd

/-- The exact certificate block with root type `6` and shape `3+2+2`. -/
def block02 : Block (Fin 7) Unit ℚ where
  roots := 3
  extension := 2
  padding := 0
  dimension := 24
  positions := canonicalPositions 3 2 0
  flags := doubleFlag 6
  matrix := Block02.matrix
  psd := Block02.matrix_psd

/-- The exact certificate block with root type `0` and shape `5+1+1`. -/
def block03 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 32
  positions := canonicalPositions 5 1 0
  flags := singleFlag 0
  matrix := Block03.matrix
  psd := Block03.matrix_psd

/-- The exact certificate block with root type `8` and shape `5+1+1`. -/
def block04 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 24
  positions := canonicalPositions 5 1 0
  flags := singleFlag 8
  matrix := Block04.matrix
  psd := Block04.matrix_psd

/-- The exact certificate block with root type `72` and shape `5+1+1`. -/
def block05 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 20
  positions := canonicalPositions 5 1 0
  flags := singleFlag 72
  matrix := Block05.matrix
  psd := Block05.matrix_psd

/-- The exact certificate block with root type `328` and shape `5+1+1`. -/
def block06 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 18
  positions := canonicalPositions 5 1 0
  flags := singleFlag 328
  matrix := Block06.matrix
  psd := Block06.matrix_psd

/-- The exact certificate block with root type `840` and shape `5+1+1`. -/
def block07 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 17
  positions := canonicalPositions 5 1 0
  flags := singleFlag 840
  matrix := Block07.matrix
  psd := Block07.matrix_psd

/-- The exact certificate block with root type `68` and shape `5+1+1`. -/
def block08 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 18
  positions := canonicalPositions 5 1 0
  flags := singleFlag 68
  matrix := Block08.matrix
  psd := Block08.matrix_psd

/-- The exact certificate block with root type `76` and shape `5+1+1`. -/
def block09 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 16
  positions := canonicalPositions 5 1 0
  flags := singleFlag 76
  matrix := Block09.matrix
  psd := Block09.matrix_psd

/-- The exact certificate block with root type `324` and shape `5+1+1`. -/
def block10 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 15
  positions := canonicalPositions 5 1 0
  flags := singleFlag 324
  matrix := Block10.matrix
  psd := Block10.matrix_psd

/-- The exact certificate block with root type `332` and shape `5+1+1`. -/
def block11 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 14
  positions := canonicalPositions 5 1 0
  flags := singleFlag 332
  matrix := Block11.matrix
  psd := Block11.matrix_psd

/-- The exact certificate block with root type `108` and shape `5+1+1`. -/
def block12 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 14
  positions := canonicalPositions 5 1 0
  flags := singleFlag 108
  matrix := Block12.matrix
  psd := Block12.matrix_psd

/-- The exact certificate block with root type `364` and shape `5+1+1`. -/
def block13 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 12
  positions := canonicalPositions 5 1 0
  flags := singleFlag 364
  matrix := Block13.matrix
  psd := Block13.matrix_psd

/-- The exact certificate block with root type `492` and shape `5+1+1`. -/
def block14 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 11
  positions := canonicalPositions 5 1 0
  flags := singleFlag 492
  matrix := Block14.matrix
  psd := Block14.matrix_psd

/-- The exact certificate block with root type `106` and shape `5+1+1`. -/
def block15 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 13
  positions := canonicalPositions 5 1 0
  flags := singleFlag 106
  matrix := Block15.matrix
  psd := Block15.matrix_psd

/-- The exact certificate block with root type `358` and shape `5+1+1`. -/
def block16 : Block (Fin 7) Unit ℚ where
  roots := 5
  extension := 1
  padding := 0
  dimension := 11
  positions := canonicalPositions 5 1 0
  flags := singleFlag 358
  matrix := Block16.matrix
  psd := Block16.matrix_psd

/-- All 17 heterogeneous blocks, in the order of the certificate file. -/
def blocks : Fin 17 → Block (Fin 7) Unit ℚ :=
  ![block00, block01, block02, block03, block04, block05, block06, block07, block08, block09, block10, block11, block12, block13, block14, block15, block16]

/-- The actual block matrices are PSD for arbitrary real vectors. -/
theorem blocks_real_psd (b : Fin 17) : ∀ x : Fin (blocks b).dimension → ℝ,
    0 ≤ quadratic (fun i j => ((blocks b).matrix i j : ℝ)) x := by
  fin_cases b
  · exact Block00.matrix_psd_real
  · exact Block01.matrix_psd_real
  · exact Block02.matrix_psd_real
  · exact Block03.matrix_psd_real
  · exact Block04.matrix_psd_real
  · exact Block05.matrix_psd_real
  · exact Block06.matrix_psd_real
  · exact Block07.matrix_psd_real
  · exact Block08.matrix_psd_real
  · exact Block09.matrix_psd_real
  · exact Block10.matrix_psd_real
  · exact Block11.matrix_psd_real
  · exact Block12.matrix_psd_real
  · exact Block13.matrix_psd_real
  · exact Block14.matrix_psd_real
  · exact Block15.matrix_psd_real
  · exact Block16.matrix_psd_real

/-- All 17 exact rational blocks are simultaneously nonnegative on any
finite weighted graph, regardless of triangles or of repeated samples. -/
theorem total_sos_nonnegative_rat {V : Type*} [Fintype V] (wt : V → ℚ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    0 ≤ density wt H (fun D => ∑ b, (blocks b).coefficient D) :=
  density_blocks_nonneg blocks wt hwt hunit H

/-- The same 17 exact blocks are nonnegative for arbitrary real weights. -/
theorem total_sos_nonnegative_real {V : Type*} [Fintype V] (wt : V → ℝ)
    (hwt : ∀ v, 0 ≤ wt v) (hunit : ∑ v, wt v = 1) (H : Configuration V Unit) :
    0 ≤ density wt H (fun D => ∑ b, (((blocks b).coefficient D : ℚ) : ℝ)) := by
  let bs : Fin 17 → Block (Fin 7) Unit ℝ := fun b =>
    (blocks b).castRational (blocks_real_psd b)
  have h := density_blocks_nonneg bs wt hwt hunit H
  simpa only [bs, Block.coefficient_castRational] using h

end FiniteFlagAlgebra.Flag7
