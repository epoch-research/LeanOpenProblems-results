import Submission.CanonicalTree

/-!
# Small sanity checks for the canonical construction

These include the simple path case, repeated floor positions, a densified
balanced tree, and the one-core-vertex star.  All checks are kernel-checked.
-/

open Finset
open scoped Classical
open E571CanonicalArithmetic E571CanonicalGraph E571CanonicalTree

-- The base placement and two densified placements for a four-vertex core.
example : (List.range 2).map (position 4 2) = [0, 2] := by decide
example : (List.range 5).map (position 4 5) = [0, 0, 1, 2, 3] := by decide
example : (List.range 9).map (position 4 9) = [0, 0, 0, 1, 1, 2, 2, 3, 3] := by decide

-- A marked leaf and the special last leaf have the prescribed actual neighbors.
example : (tree 4 9 (by decide) (by decide)).Adj
    (Sum.inr (Sum.inl ⟨4, by decide⟩)) (Sum.inl ⟨3, by decide⟩) := by
  apply (tree_marked_adjacency 4 9 (by decide) (by decide) _ _).2
  norm_num

example : (tree 4 9 (by decide) (by decide)).Adj
    (Sum.inr (Sum.inr ())) (Sum.inl ⟨3, by decide⟩) := by
  apply (tree_last_adjacency 4 9 (by decide) (by decide) _).2
  norm_num

-- A concrete instance of the incident-edge inequality in a densified tree.
example : 9 ≤ 4 *
    (E571Greedy.incidentEdges (graph (floorParent (a := 4) (k := 5) (by decide) (by decide)))
      (coreSet (k := 5) ({⟨1, by decide⟩} : Finset (Fin 4)))).card := by
  have h := core_balance (a := 4) (k := 5) (by decide) (by decide)
    ({⟨1, by decide⟩} : Finset (Fin 4))
  simpa using h

-- a=4, b=9 gives 10 vertices, 6 roots, 9 edges, and all-subset balance.
example : ∃ (G : SimpleGraph (Fin 10)) (R : Finset (Fin 10)),
    G.IsTree ∧ R.card = 6 ∧ Rᶜ.card = 4 ∧ G.edgeFinset.card = 9 ∧
    ∀ S ⊆ Rᶜ, 9 * S.card ≤ 4 * (G.edgeFinset.filter
      (fun e => ∃ v ∈ S, v ∈ e)).card := by
  obtain ⟨G, R, ht, _, hr, hu, he, _, hb⟩ :=
    balanced_tree_on_fin_of_params 4 9 (by decide) (by decide)
  refine ⟨G, R, ht, ?_, hu, he, hb⟩
  simpa using hr

-- Boundary case a=1 is a seven-rooted-leaf star, not an empty path.
example : ∃ (G : SimpleGraph (Fin 8)) (R : Finset (Fin 8)),
    G.IsTree ∧ R.card = 7 ∧ Rᶜ.card = 1 ∧ G.edgeFinset.card = 7 ∧
    ∀ S ⊆ Rᶜ, 7 * S.card ≤ (G.edgeFinset.filter
      (fun e => ∃ v ∈ S, v ∈ e)).card := by
  obtain ⟨G, R, ht, _, hr, hu, he, _, hb⟩ :=
    balanced_tree_on_fin_of_params 1 7 (by decide) (by decide)
  refine ⟨G, R, ht, ?_, hu, he, ?_⟩
  · simpa using hr
  · simpa using hb

example : (2 : ℚ) - 4 / 9 = 14 / 9 := by norm_num
