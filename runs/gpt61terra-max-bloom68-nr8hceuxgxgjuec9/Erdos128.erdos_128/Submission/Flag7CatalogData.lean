import Submission.Flag7CatalogCore

set_option Elab.async false

/-!
# Finite candidate graph representatives

These adjacency codes are merely candidate representatives. Their exhaustive
coverage is established in `Flag7CatalogStep0` through `Flag7CatalogStep6`
by independently kernel-checking every independent one-vertex extension.
Bit positions are lexicographic unordered pairs.
-/

namespace FiniteFlagAlgebra.Flag7Catalog
open FiniteFlagAlgebra.Flag7Catalog
open scoped Matrix

/-- Candidate codes on 0 vertices. -/
def codes0 : Fin 1 → ℕ := ![0]

def reps0 (i : Fin 1) : Graph 0 := graphOfCode 0 (codes0 i)

/-- Candidate codes on 1 vertices. -/
def codes1 : Fin 1 → ℕ := ![0]

def reps1 (i : Fin 1) : Graph 1 := graphOfCode 1 (codes1 i)

/-- Candidate codes on 2 vertices. -/
def codes2 : Fin 2 → ℕ := ![0, 1]

def reps2 (i : Fin 2) : Graph 2 := graphOfCode 2 (codes2 i)

/-- Candidate codes on 3 vertices. -/
def codes3 : Fin 3 → ℕ := ![0, 2, 6]

def reps3 (i : Fin 3) : Graph 3 := graphOfCode 3 (codes3 i)

/-- Candidate codes on 4 vertices. -/
def codes4 : Fin 7 → ℕ := ![0, 4, 20, 52, 18, 22, 30]

def reps4 (i : Fin 7) : Graph 4 := graphOfCode 4 (codes4 i)

/-- Candidate codes on 5 vertices. -/
def codes5 : Fin 14 → ℕ := ![0, 8, 72, 328, 840, 68, 76, 324, 332, 108, 364, 492, 106, 358]

def reps5 (i : Fin 14) : Graph 5 := graphOfCode 5 (codes5 i)

/-- Candidate codes on 6 vertices. -/
def codes6 : Fin 38 → ℕ := ![0, 16, 272, 2320, 10512, 26896, 264, 280, 2312, 2328, 10504, 10520, 408, 2456, 10376, 10392, 10648, 26760, 3480, 9624, 11672, 15768, 404, 2180, 2196, 2452, 2460, 8588, 10636, 1428, 3460, 3476, 11660, 2524, 3404, 3420, 3548, 4060]

def reps6 (i : Fin 38) : Graph 6 := graphOfCode 6 (codes6 i)

/-- Candidate codes on 7 vertices. -/
def codes7 : Fin 107 → ℕ := ![0, 32, 1056, 17440, 148512, 672800, 1721376, 1040, 1072, 17424, 17456, 148496, 148528, 672784, 672816, 1584, 17968, 147984, 148016, 149040, 672272, 672304, 673328, 1196560, 1720848, 26160, 140848, 157232, 664112, 665136, 681520, 222768, 615984, 747056, 1009200, 1576, 16904, 16936, 17960, 147976, 148008, 149032, 17976, 149016, 149048, 525848, 542232, 673304, 9768, 26120, 26152, 139816, 140840, 157192, 157224, 1188392, 157240, 550424, 665112, 681496, 91688, 222728, 222760, 222776, 747032, 18232, 149304, 25880, 25912, 156952, 156984, 680216, 1712408, 26424, 141112, 157496, 75048, 91432, 222504, 745736, 222488, 222520, 745752, 223032, 484648, 30520, 161592, 218936, 227128, 259896, 9508, 25892, 25876, 25908, 155924, 156948, 680724, 26412, 156428, 157452, 83756, 91948, 30500, 30516, 161556, 96044, 30380]

def reps7 (i : Fin 107) : Graph 7 := graphOfCode 7 (codes7 i)

end FiniteFlagAlgebra.Flag7Catalog
