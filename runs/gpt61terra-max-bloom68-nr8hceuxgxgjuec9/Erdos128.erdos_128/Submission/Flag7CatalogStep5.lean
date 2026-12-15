import Submission.Flag7CatalogData

set_option Elab.async false

/-! # Exhaustive independent one-vertex extensions from order 5 to 6

Every row is an untrusted candidate list. Its corresponding theorem performs
an exact kernel check for all Boolean neighborhoods of that representative.
-/
namespace FiniteFlagAlgebra.Flag7Catalog
open scoped BigOperators Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Untrusted permutation witnesses for root representative 0. -/
def witness5_00 : Array Witness := #[(0, []), (1, []), (1, [(0, 1)]), (2, []), (1, [(0, 1), (1, 2)]), (2, [(1, 2)]), (2, [(0, 2), (1, 2)]), (3, []), (1, [(0, 1), (1, 2), (2, 3)]), (2, [(1, 2), (2, 3)]), (2, [(0, 2), (1, 2), (2, 3)]), (3, [(2, 3)]), (2, [(0, 2), (1, 3)]), (3, [(1, 3), (2, 3)]), (3, [(0, 3), (1, 3), (2, 3)]), (4, []), (1, [(0, 1), (1, 2), (2, 3), (3, 4)]), (2, [(1, 2), (2, 3), (3, 4)]), (2, [(0, 2), (1, 2), (2, 3), (3, 4)]), (3, [(2, 3), (3, 4)]), (2, [(0, 2), (1, 3), (3, 4)]), (3, [(1, 3), (2, 3), (3, 4)]), (3, [(0, 3), (1, 3), (2, 3), (3, 4)]), (4, [(3, 4)]), (2, [(0, 2), (1, 3), (2, 4), (3, 4)]), (3, [(1, 3), (2, 4)]), (3, [(0, 3), (1, 3), (2, 4)]), (4, [(2, 4), (3, 4)]), (3, [(0, 3), (1, 4), (2, 3), (3, 4)]), (4, [(1, 4), (2, 4), (3, 4)]), (4, [(0, 4), (1, 4), (2, 4), (3, 4)]), (5, [])]

theorem check5_00 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 0) adj
      (witness5_00[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 1. -/
def witness5_01 : Array Witness := #[(1, [(4, 5)]), (2, [(0, 5), (1, 2), (2, 3), (3, 4), (4, 5)]), (6, []), (7, []), (6, [(1, 2)]), (7, [(1, 2)]), (8, []), (9, []), (6, [(1, 2), (2, 3)]), (7, [(1, 2), (2, 3)]), (8, [(2, 3)]), (9, [(2, 3)]), (8, [(1, 3), (2, 3)]), (9, [(1, 3), (2, 3)]), (10, []), (11, []), (2, [(1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (7, [(0, 1), (1, 4), (4, 5)]), (0, []), (7, [(0, 1), (1, 2), (2, 4), (4, 5)]), (0, []), (9, [(0, 4)]), (0, []), (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (9, [(0, 4), (2, 3)]), (0, []), (9, [(0, 4), (1, 3), (2, 3)]), (0, []), (11, [(0, 4)]), (0, [])]

theorem check5_01 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 1) adj
      (witness5_01[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 2. -/
def witness5_02 : Array Witness := #[(2, [(4, 5)]), (7, [(4, 5)]), (7, [(0, 1), (4, 5)]), (12, []), (8, [(0, 1), (1, 2), (4, 5)]), (22, [(0, 5), (1, 3), (2, 4), (3, 4), (4, 5)]), (22, [(0, 3), (1, 5), (2, 4), (3, 4)]), (13, []), (8, [(0, 1), (1, 2), (2, 3), (4, 5)]), (22, [(0, 5), (1, 3), (3, 4), (4, 5)]), (22, [(0, 3), (1, 5), (3, 4)]), (13, [(2, 3)]), (14, []), (15, []), (15, [(0, 1)]), (16, []), (3, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (9, [(0, 1), (1, 2), (2, 4), (4, 5)]), (0, []), (0, []), (0, []), (9, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (17, []), (0, []), (0, []), (0, [])]

theorem check5_02 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 2) adj
      (witness5_02[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 3. -/
def witness5_03 : Array Witness := #[(3, [(4, 5)]), (9, [(4, 5)]), (9, [(0, 1), (4, 5)]), (13, [(4, 5)]), (9, [(0, 1), (1, 2), (4, 5)]), (13, [(1, 2), (4, 5)]), (13, [(0, 2), (1, 2), (4, 5)]), (18, []), (10, [(0, 1), (1, 2), (2, 3), (4, 5)]), (15, [(1, 2), (2, 3), (4, 5)]), (15, [(0, 2), (1, 2), (2, 3), (4, 5)]), (19, []), (15, [(0, 2), (1, 3), (4, 5)]), (19, [(1, 2)]), (19, [(0, 2), (1, 2)]), (20, []), (4, [(3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (11, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_03 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 3) adj
      (witness5_03[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 4. -/
def witness5_04 : Array Witness := #[(4, [(4, 5)]), (11, [(4, 5)]), (11, [(0, 1), (4, 5)]), (16, [(4, 5)]), (11, [(0, 1), (1, 2), (4, 5)]), (16, [(1, 2), (4, 5)]), (16, [(0, 2), (1, 2), (4, 5)]), (20, [(4, 5)]), (11, [(0, 1), (1, 2), (2, 3), (4, 5)]), (16, [(1, 2), (2, 3), (4, 5)]), (16, [(0, 2), (1, 2), (2, 3), (4, 5)]), (20, [(2, 3), (4, 5)]), (16, [(0, 2), (1, 3), (4, 5)]), (20, [(1, 3), (2, 3), (4, 5)]), (20, [(0, 3), (1, 3), (2, 3), (4, 5)]), (21, []), (5, [(4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_04 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 4) adj
      (witness5_04[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 5. -/
def witness5_05 : Array Witness := #[(6, [(3, 4), (4, 5)]), (8, [(0, 5), (1, 5), (2, 3), (3, 5)]), (8, [(1, 5), (2, 3), (3, 4), (4, 5)]), (22, []), (23, []), (24, []), (24, [(0, 1), (3, 4)]), (25, []), (8, [(0, 1), (2, 3), (3, 5)]), (0, []), (22, [(0, 3)]), (0, []), (24, [(0, 2), (2, 3), (3, 5)]), (0, []), (25, [(0, 3)]), (0, []), (8, [(2, 3), (3, 4), (4, 5)]), (22, [(1, 4)]), (0, []), (0, []), (24, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (25, [(1, 4)]), (0, []), (0, []), (22, [(0, 3), (1, 4)]), (0, []), (0, []), (0, []), (25, [(0, 3), (1, 4)]), (0, []), (0, []), (0, [])]

theorem check5_05 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 5) adj
      (witness5_05[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 6. -/
def witness5_06 : Array Witness := #[(7, [(3, 4), (4, 5)]), (9, [(0, 5), (1, 4), (2, 3), (3, 4), (4, 5)]), (22, [(4, 5)]), (13, [(0, 5), (1, 4), (2, 3), (4, 5)]), (24, [(1, 2), (4, 5)]), (25, [(0, 5), (1, 3), (2, 4), (3, 4), (4, 5)]), (29, [(4, 5)]), (26, []), (22, [(0, 5), (1, 3), (4, 5)]), (0, []), (27, []), (0, []), (29, [(0, 1), (1, 2), (2, 3), (3, 5)]), (0, []), (28, []), (0, []), (9, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (25, [(1, 2), (2, 4), (4, 5)]), (0, []), (0, []), (0, []), (13, [(1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (26, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, [])]

theorem check5_06 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 6) adj
      (witness5_06[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 7. -/
def witness5_07 : Array Witness := #[(8, [(3, 4), (4, 5)]), (14, [(0, 4), (1, 2), (2, 3), (3, 4), (4, 5)]), (24, [(0, 1), (3, 4), (4, 5)]), (29, []), (24, [(0, 1), (1, 2), (3, 4), (4, 5)]), (29, [(1, 2)]), (30, []), (31, []), (14, [(1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (29, [(0, 2), (1, 5), (2, 3), (3, 4)]), (0, []), (29, [(0, 2), (1, 3), (2, 5), (3, 4), (4, 5)]), (0, []), (31, [(0, 3)]), (0, []), (10, [(3, 4), (4, 5)]), (15, [(0, 4), (1, 2), (2, 3), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (15, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_07 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 7) adj
      (witness5_07[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 8. -/
def witness5_08 : Array Witness := #[(9, [(3, 4), (4, 5)]), (17, [(0, 4), (1, 2), (2, 3), (3, 4), (4, 5)]), (25, [(4, 5)]), (26, [(4, 5)]), (25, [(1, 2), (4, 5)]), (26, [(1, 2), (4, 5)]), (31, [(4, 5)]), (33, [(0, 5), (1, 3), (2, 4), (3, 4), (4, 5)]), (15, [(1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (28, [(0, 1), (1, 3), (3, 4), (4, 5)]), (0, []), (28, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (32, []), (0, []), (11, [(3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (16, [(1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_08 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 8) adj
      (witness5_08[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 9. -/
def witness5_09 : Array Witness := #[(12, [(3, 4), (4, 5)]), (13, [(0, 5), (1, 4), (2, 3), (3, 5)]), (13, [(0, 4), (1, 5), (2, 3), (3, 4), (4, 5)]), (18, [(0, 4), (1, 5), (2, 3), (3, 4), (4, 5)]), (30, [(0, 1), (1, 2), (3, 4), (4, 5)]), (31, [(0, 5), (1, 4), (2, 3), (3, 4)]), (31, [(0, 4), (1, 5), (2, 3), (3, 5), (4, 5)]), (33, []), (13, [(2, 3), (3, 5)]), (0, []), (0, []), (0, []), (31, [(0, 1), (1, 2), (2, 3), (3, 5)]), (0, []), (0, []), (0, []), (13, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (31, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (18, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (33, [(0, 3), (1, 4)]), (0, []), (0, []), (0, [])]

theorem check5_09 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 9) adj
      (witness5_09[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 10. -/
def witness5_10 : Array Witness := #[(13, [(3, 4), (4, 5)]), (26, [(3, 4), (4, 5)]), (26, [(0, 1), (3, 4), (4, 5)]), (33, [(4, 5)]), (31, [(0, 1), (1, 2), (3, 4), (4, 5)]), (35, [(4, 5)]), (35, [(0, 1), (4, 5)]), (36, []), (19, [(3, 5)]), (0, []), (0, []), (0, []), (32, [(0, 1), (1, 2), (3, 5)]), (0, []), (0, []), (0, []), (16, [(3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (20, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_10 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 10) adj
      (witness5_10[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 11. -/
def witness5_11 : Array Witness := #[(18, [(3, 4), (4, 5)]), (33, [(0, 5), (1, 3), (2, 4), (3, 5), (4, 5)]), (33, [(0, 3), (1, 5), (2, 4), (4, 5)]), (36, [(3, 4), (4, 5)]), (33, [(0, 3), (1, 4), (2, 5)]), (36, [(1, 2), (3, 4), (4, 5)]), (36, [(0, 2), (1, 2), (3, 4), (4, 5)]), (37, []), (20, [(3, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (20, [(3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (21, [(3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_11 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 11) adj
      (witness5_11[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 12. -/
def witness5_12 : Array Witness := #[(22, [(2, 3), (3, 4), (4, 5)]), (15, [(0, 5), (1, 4), (3, 4), (4, 5)]), (15, [(0, 4), (1, 5), (2, 5), (3, 5)]), (19, [(0, 4), (1, 5)]), (29, [(0, 1), (2, 4), (4, 5)]), (0, []), (28, [(1, 5), (2, 4), (3, 4)]), (0, []), (29, [(2, 3), (3, 4), (4, 5)]), (28, [(0, 5), (1, 5), (3, 4)]), (0, []), (0, []), (34, [(2, 4), (3, 5), (4, 5)]), (0, []), (0, []), (0, []), (25, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (31, [(0, 1), (2, 4), (4, 5)]), (0, []), (0, []), (0, []), (31, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (35, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, [])]

theorem check5_12 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 12) adj
      (witness5_12[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Untrusted permutation witnesses for root representative 13. -/
def witness5_13 : Array Witness := #[(27, [(2, 3), (3, 4), (4, 5)]), (28, [(0, 5), (1, 5), (2, 5)]), (28, [(1, 5), (2, 4), (4, 5)]), (32, [(0, 4), (1, 5), (2, 4), (3, 5), (4, 5)]), (28, [(0, 1), (2, 5), (3, 4)]), (0, []), (32, [(1, 5), (2, 4), (4, 5)]), (0, []), (28, [(0, 1), (1, 3), (2, 4), (3, 5), (4, 5)]), (0, []), (0, []), (0, []), (32, [(0, 1), (2, 5), (3, 4)]), (0, []), (0, []), (0, []), (28, [(2, 3), (3, 4), (4, 5)]), (32, [(0, 4), (1, 3), (2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (32, [(2, 3), (3, 4), (4, 5)]), (0, []), (0, []), (0, []), (0, []), (0, []), (0, []), (0, [])]

theorem check5_13 : ∀ adj : Fin 5 → Bool,
    extensionCheck (by decide : 0 < 38) reps6 (reps5 13) adj
      (witness5_13[neighborhoodCode adj]?.getD (0, [])) = true := by
  decide +kernel

/-- Every independent one-vertex extension is represented. -/
theorem extensions5 : ∀ i adj, Independent (reps5 i) adj →
    ∃ j, Iso (extend (reps5 i) adj) (reps6 j) := by
  intro i adj hind
  fin_cases i
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 0) adj
      (witness5_00[neighborhoodCode adj]?.getD (0, [])) hind (check5_00 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 1) adj
      (witness5_01[neighborhoodCode adj]?.getD (0, [])) hind (check5_01 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 2) adj
      (witness5_02[neighborhoodCode adj]?.getD (0, [])) hind (check5_02 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 3) adj
      (witness5_03[neighborhoodCode adj]?.getD (0, [])) hind (check5_03 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 4) adj
      (witness5_04[neighborhoodCode adj]?.getD (0, [])) hind (check5_04 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 5) adj
      (witness5_05[neighborhoodCode adj]?.getD (0, [])) hind (check5_05 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 6) adj
      (witness5_06[neighborhoodCode adj]?.getD (0, [])) hind (check5_06 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 7) adj
      (witness5_07[neighborhoodCode adj]?.getD (0, [])) hind (check5_07 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 8) adj
      (witness5_08[neighborhoodCode adj]?.getD (0, [])) hind (check5_08 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 9) adj
      (witness5_09[neighborhoodCode adj]?.getD (0, [])) hind (check5_09 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 10) adj
      (witness5_10[neighborhoodCode adj]?.getD (0, [])) hind (check5_10 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 11) adj
      (witness5_11[neighborhoodCode adj]?.getD (0, [])) hind (check5_11 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 12) adj
      (witness5_12[neighborhoodCode adj]?.getD (0, [])) hind (check5_12 adj)
  · exact extensionCheck_sound (by decide : 0 < 38) reps6 (reps5 13) adj
      (witness5_13[neighborhoodCode adj]?.getD (0, [])) hind (check5_13 adj)

end FiniteFlagAlgebra.Flag7Catalog
