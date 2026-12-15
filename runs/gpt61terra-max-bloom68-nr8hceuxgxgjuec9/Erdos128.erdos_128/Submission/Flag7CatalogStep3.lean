import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 3 to 4

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness3_00 : Array Witness := #[(0, []), (1, []), (1, [(0, 1)]), (2, []), (1, [(0, 1), (1, 2)]), (2, [(1, 2)]), (2, [(0, 2), (1, 2)]), (3, [])]

theorem check3_00 : ∀ adj : Fin 3 → Bool,
    extensionCheck (by decide : 0 < 7) reps4 (reps3 0) adj
      (witness3_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 1. -/
def witness3_01 : Array Witness := #[(1, [(2, 3)]), (2, [(0, 3), (1, 2), (2, 3)]), (4, []), (5, []), (2, [(1, 2), (2, 3)]), (0, []), (5, [(0, 1), (1, 2), (2, 3)]), (0, [])]

theorem check3_01 : ∀ adj : Fin 3 → Bool,
    extensionCheck (by decide : 0 < 7) reps4 (reps3 1) adj
      (witness3_01[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 2. -/
def witness3_02 : Array Witness := #[(2, [(2, 3)]), (5, [(2, 3)]), (5, [(0, 1), (2, 3)]), (6, []), (3, [(2, 3)]), (0, []), (0, []), (0, [])]

theorem check3_02 : ∀ adj : Fin 3 → Bool,
    extensionCheck (by decide : 0 < 7) reps4 (reps3 2) adj
      (witness3_02[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions3 : ∀ i adj, Independent (reps3 i) adj →
    ∃ j, Iso (extend (reps3 i) adj) (reps4 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 7) reps4 (reps3 0) adj
      (witness3_00[neighborhoodCode adj]?.getD (0, [])) hind (check3_00 adj)
  · exact extensionCheck_sound (by decide : 0 < 7) reps4 (reps3 1) adj
      (witness3_01[neighborhoodCode adj]?.getD (0, [])) hind (check3_01 adj)
  · exact extensionCheck_sound (by decide : 0 < 7) reps4 (reps3 2) adj
      (witness3_02[neighborhoodCode adj]?.getD (0, [])) hind (check3_02 adj)

end FiniteFlagAlgebra.Flag7Catalog
