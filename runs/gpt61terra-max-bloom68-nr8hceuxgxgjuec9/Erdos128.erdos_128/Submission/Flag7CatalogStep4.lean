import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 4 to 5

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness4_00 : Array Witness := #[(0, []), (1, []), (1, [(0, 1)]), (2, []), (1, [(0, 1), (1, 2)]), (2, [(1, 2)]), (2, [(0, 2), (1, 2)]), (3, []), (1, [(0, 1), (1, 2), (2, 3)]), (2, [(1, 2), (2, 3)]), (2, [(0, 2), (1, 2), (2, 3)]), (3, [(2, 3)]), (2, [(0, 2), (1, 3)]), (3, [(1, 3), (2, 3)]), (3, [(0, 3), (1, 3), (2, 3)]), (4, [])]

theorem check4_00 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 0) adj
      (witness4_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 1. -/
def witness4_01 : Array Witness := #[(1, [(3, 4)]), (2, [(0, 4), (1, 2), (2, 3), (3, 4)]), (5, []), (6, []), (5, [(1, 2)]), (6, [(1, 2)]), (7, []), (8, []), (2, [(1, 2), (2, 3), (3, 4)]), (0, []), (6, [(0, 1), (1, 3), (3, 4)]), (0, []), (6, [(0, 1), (1, 2), (2, 3), (3, 4)]), (0, []), (8, [(0, 3)]), (0, [])]

theorem check4_01 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 1) adj
      (witness4_01[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 2. -/
def witness4_02 : Array Witness := #[(2, [(3, 4)]), (6, [(3, 4)]), (6, [(0, 1), (3, 4)]), (9, []), (7, [(0, 1), (1, 2), (3, 4)]), (12, [(0, 4), (1, 2), (2, 3), (3, 4)]), (12, [(0, 2), (1, 4), (2, 3)]), (10, []), (3, [(2, 3), (3, 4)]), (0, []), (0, []), (0, []), (8, [(0, 1), (1, 2), (2, 3), (3, 4)]), (0, []), (0, []), (0, [])]

theorem check4_02 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 2) adj
      (witness4_02[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 3. -/
def witness4_03 : Array Witness := #[(3, [(3, 4)]), (8, [(3, 4)]), (8, [(0, 1), (3, 4)]), (10, [(3, 4)]), (8, [(0, 1), (1, 2), (3, 4)]), (10, [(1, 2), (3, 4)]), (10, [(0, 2), (1, 2), (3, 4)]), (11, []), (4, [(3, 4)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check4_03 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 3) adj
      (witness4_03[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 4. -/
def witness4_04 : Array Witness := #[(5, [(2, 3), (3, 4)]), (7, [(0, 4), (1, 4), (2, 4)]), (7, [(1, 4), (2, 3), (3, 4)]), (12, []), (7, [(0, 1), (2, 4)]), (0, []), (12, [(0, 2)]), (0, []), (7, [(2, 3), (3, 4)]), (12, [(1, 3)]), (0, []), (0, []), (12, [(0, 2), (1, 3)]), (0, []), (0, []), (0, [])]

theorem check4_04 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 4) adj
      (witness4_04[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 5. -/
def witness4_05 : Array Witness := #[(6, [(2, 3), (3, 4)]), (8, [(0, 4), (1, 3), (2, 3), (3, 4)]), (12, [(3, 4)]), (10, [(0, 4), (1, 3), (3, 4)]), (12, [(0, 4), (1, 2), (3, 4)]), (0, []), (13, []), (0, []), (8, [(2, 3), (3, 4)]), (0, []), (0, []), (0, []), (10, [(1, 2), (2, 3), (3, 4)]), (0, []), (0, []), (0, [])]

theorem check4_05 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 5) adj
      (witness4_05[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 6. -/
def witness4_06 : Array Witness := #[(9, [(2, 3), (3, 4)]), (10, [(0, 4), (1, 3), (2, 4)]), (10, [(0, 3), (1, 4), (2, 3), (3, 4)]), (11, [(0, 3), (1, 4), (2, 3), (3, 4)]), (10, [(2, 4)]), (0, []), (0, []), (0, []), (10, [(2, 3), (3, 4)]), (0, []), (0, []), (0, []), (11, [(2, 3), (3, 4)]), (0, []), (0, []), (0, [])]

theorem check4_06 : ∀ adj : Fin 4 → Bool,
    extensionCheck (by decide : 0 < 14) reps5 (reps4 6) adj
      (witness4_06[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions4 : ∀ i adj, Independent (reps4 i) adj →
    ∃ j, Iso (extend (reps4 i) adj) (reps5 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 0) adj
      (witness4_00[neighborhoodCode adj]?.getD (0, [])) hind (check4_00 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 1) adj
      (witness4_01[neighborhoodCode adj]?.getD (0, [])) hind (check4_01 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 2) adj
      (witness4_02[neighborhoodCode adj]?.getD (0, [])) hind (check4_02 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 3) adj
      (witness4_03[neighborhoodCode adj]?.getD (0, [])) hind (check4_03 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 4) adj
      (witness4_04[neighborhoodCode adj]?.getD (0, [])) hind (check4_04 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 5) adj
      (witness4_05[neighborhoodCode adj]?.getD (0, [])) hind (check4_05 adj)
  · exact extensionCheck_sound (by decide : 0 < 14) reps5 (reps4 6) adj
      (witness4_06[neighborhoodCode adj]?.getD (0, [])) hind (check4_06 adj)

end FiniteFlagAlgebra.Flag7Catalog
