import FormalConjecturesUtil
import Submission.LowerBoundJoin

/-!
# The classical Erdős–Szekeres lower construction

Pascal blocks and their successive high joins give `2^(n-2)` points in general
position with no convex `n`-gon. This is only the lower half of the classical
extremal problem, and is independent of any conjectured upper bound.
-/

open EuclideanGeometry
open scoped BigOperators

namespace LowerBound

/-- A Pascal cup/cap block. Its intentionally non-sharp convex-subset bound
`p + q + 1` is enough for the final assembly. -/
theorem pascal_block (p q : ℕ) :
    ∃ s : Finset ℝ², s.card = (p + q).choose p ∧
      Profile s (p + 1) (q + 1) (p + q + 1) := by
  classical
  induction p generalizing q with
  | zero =>
    refine ⟨{0}, by simp, ?_⟩
    exact (profile_singleton 0).mono (by omega) (by omega) (by omega)
  | succ p ihp =>
    induction q with
    | zero =>
      refine ⟨{0}, by simp, ?_⟩
      exact (profile_singleton 0).mono (by omega) (by omega) (by omega)
    | succ q ihq =>
      obtain ⟨L, hLc, hL⟩ := ihp (q + 1)
      obtain ⟨R, hRc, hR⟩ := ihq
      obtain ⟨s, hsc, hs⟩ := join_profiles (u := p + 2) (h := q + 2) (c := p + q + 3)
        hL hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      refine ⟨s, ?_, ?_⟩
      · rw [hsc, hLc, hRc]
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
          using (Nat.choose_succ_succ (p + q + 1) p).symm
      · convert hs using 1
        omega

/-- Assemble an initial segment of row `m` of Pascal's triangle. The prefix
has cup bound `k+1`, while the cap and convex-subset bounds stay at `m+1`.
At the next join the mixed bound is exactly `(k+1) + (m-k) = m+1`. -/
theorem pascal_prefix (m k : ℕ) : k ≤ m →
    ∃ s : Finset ℝ², s.card = ∑ i ∈ Finset.range (k + 1), m.choose i ∧
      Profile s (k + 1) (m + 1) (m + 1) := by
  classical
  induction k with
  | zero =>
    intro _
    refine ⟨{0}, by simp, ?_⟩
    exact (profile_singleton 0).mono (by omega) (by omega) (by omega)
  | succ k ih =>
    intro hk
    obtain ⟨L, hLc, hL⟩ := ih (by omega)
    obtain ⟨R, hRc, hR⟩ := pascal_block (k + 1) (m - (k + 1))
    have heq : k + 1 + (m - (k + 1)) = m := by omega
    obtain ⟨s, hsc, hs⟩ := join_profiles (u := k + 2) (h := m + 1) (c := m + 1)
      hL hR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨s, ?_, ?_⟩
    · rw [hsc, hLc, hRc, heq]
      exact (Finset.sum_range_succ _ (k + 1)).symm
    · convert hs using 1

/-- Parametric exponential construction, retaining all three profile bounds. -/
theorem exponential_profile (m : ℕ) :
    ∃ s : Finset ℝ², s.card = 2 ^ m ∧ Profile s (m + 1) (m + 1) (m + 1) := by
  obtain ⟨s, hcard, hs⟩ := pascal_prefix m m le_rfl
  exact ⟨s, hcard.trans (Nat.sum_range_choose m), hs⟩

/-- The classical ES lower construction, in the actual geometric predicates.
This proves no upper bound and does not use any unproved ES assertion. -/
theorem classical_ES_lower (n : ℕ) (hn : 3 ≤ n) :
    ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  obtain ⟨pts, hcard, hp⟩ := exponential_profile (n - 2)
  exact ⟨pts, hcard, hp.nonTrilinear, hp.not_hasConvexNGon (by omega)⟩

end LowerBound

