import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 0 to 1

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness0_00 : Array Witness := #[(0, [])]

theorem check0_00 : ∀ adj : Fin 0 → Bool,
    extensionCheck (by decide : 0 < 1) reps1 (reps0 0) adj
      (witness0_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions0 : ∀ i adj, Independent (reps0 i) adj →
    ∃ j, Iso (extend (reps0 i) adj) (reps1 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 1) reps1 (reps0 0) adj
      (witness0_00[neighborhoodCode adj]?.getD (0, [])) hind (check0_00 adj)

end FiniteFlagAlgebra.Flag7Catalog
