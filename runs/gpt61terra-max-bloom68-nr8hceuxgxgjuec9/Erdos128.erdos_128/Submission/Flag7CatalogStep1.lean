import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 1 to 2

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness1_00 : Array Witness := #[(0, []), (1, [])]

theorem check1_00 : ∀ adj : Fin 1 → Bool,
    extensionCheck (by decide : 0 < 2) reps2 (reps1 0) adj
      (witness1_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions1 : ∀ i adj, Independent (reps1 i) adj →
    ∃ j, Iso (extend (reps1 i) adj) (reps2 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 2) reps2 (reps1 0) adj
      (witness1_00[neighborhoodCode adj]?.getD (0, [])) hind (check1_00 adj)

end FiniteFlagAlgebra.Flag7Catalog
