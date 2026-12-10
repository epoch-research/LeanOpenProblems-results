import Submission.Bounds.LowerBound
import Submission.Existence.HappyEnding

/-!
# Independently verified partial Erdős--Szekeres bounds

This module exports the exponential lower construction and the classical
cup--cap upper bound. In particular, a finite forcing cardinality exists for
every natural number of vertices (including the trivial cases zero and one).

The lower construction comes from prover-31; the existence proof comes from
prover-2 and the source-only cup--cap development by Jineon Baek. This module
does not import the problem specification and does not assert the sharp upper
bound. The exact Erdős--Szekeres equality remains unresolved.
-/

open scoped EuclideanGeometry
open EuclideanGeometry

namespace Erdos107.PartialBounds

/-- The general exponential lower construction: `2^(n-2)` points in general
position need not contain a convex `n`-gon. -/
theorem exists_lower_configuration (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  have hn' : n - 2 + 2 = n := Nat.sub_add_cancel (by omega : 2 ≤ n)
  simpa only [hn'] using LowerGeometry.exists_exponential_no_gon (n - 2)

/-- The classical (not conjecturally sharp) binomial upper bound. -/
theorem classical_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    ∀ pts : Finset ℝ²,
      pts.card = Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  intro pts hcard hgp
  apply Existence.hasConvexNGon_of_card_gt_choose hn pts hgp
  omega

/-- Every number of vertices admits some finite forcing cardinality. -/
theorem exists_universal_card (n : ℕ) :
    ∃ N : ℕ, ∀ pts : Finset ℝ², pts.card = N →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n (pts : Set ℝ²) := by
  classical
  cases n with
  | zero =>
    refine ⟨0, ?_⟩
    intro pts _ _
    exact ⟨∅, by simp, by simp, by simp [ConvexIndep]⟩
  | succ n =>
    cases n with
    | zero =>
      refine ⟨1, ?_⟩
      intro pts hcard _
      obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨{p}, by simp, Set.Subset.rfl, by simp [ConvexIndep]⟩
    | succ n =>
      exact ⟨_, classical_upper_bound (n + 1 + 1) (by omega)⟩

end Erdos107.PartialBounds
