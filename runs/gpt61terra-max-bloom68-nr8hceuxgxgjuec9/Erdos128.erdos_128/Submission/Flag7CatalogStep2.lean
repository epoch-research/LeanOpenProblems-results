import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 2 to 3

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness2_00 : Array Witness := #[(0, []), (1, []), (1, [(0, 1)]), (2, [])]

theorem check2_00 : ∀ adj : Fin 2 → Bool,
    extensionCheck (by decide : 0 < 3) reps3 (reps2 0) adj
      (witness2_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 1. -/
def witness2_01 : Array Witness := #[(1, [(1, 2)]), (2, [(0, 2), (1, 2)]), (2, [(1, 2)]), (0, [])]

theorem check2_01 : ∀ adj : Fin 2 → Bool,
    extensionCheck (by decide : 0 < 3) reps3 (reps2 1) adj
      (witness2_01[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions2 : ∀ i adj, Independent (reps2 i) adj →
    ∃ j, Iso (extend (reps2 i) adj) (reps3 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 3) reps3 (reps2 0) adj
      (witness2_00[neighborhoodCode adj]?.getD (0, [])) hind (check2_00 adj)
  · exact extensionCheck_sound (by decide : 0 < 3) reps3 (reps2 1) adj
      (witness2_01[neighborhoodCode adj]?.getD (0, [])) hind (check2_01 adj)

end FiniteFlagAlgebra.Flag7Catalog
