import FormalConjecturesUtil
import Submission.GeometryReduction
import Submission.FivePoints
import Submission.FourPointExample
import Submission.QuadrilateralCriterion

/-!
# Erdős Problem 107

*References:*
- [erdosproblems.com/107](https://www.erdosproblems.com/107)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_ending_problem)
-/

open Filter
open EuclideanGeometry

namespace Erdos107

/-- The set of $N$ such that any $N$ points in the plane, no three on a line,
contain a convex $n$-gon. -/
def cardSet (n : ℕ) := { N | ∀ (pts : Finset ℝ²), pts.card = N → NonTrilinear (pts : Set ℝ²) →
  HasConvexNGon n pts }

/-- The function $f(n)$ specified in `erdos_107`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf (cardSet n)


/-- Forcing a polygon at a given size also forces it at every larger size. -/
theorem cardSet_upward (n N M : ℕ) (hNM : N ≤ M)
    (hN : N ∈ cardSet n) : M ∈ cardSet n := by
  intro pts hcard hgen
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq (hcard ▸ hNM)
  have hsub' : (s : Set ℝ²) ⊆ pts := by simpa using hsub
  exact Geometry.hasConvexNGon_mono hsub'
    (hN s hs (Geometry.nonTrilinear_mono hsub' hgen))

/-- Exact positive thresholds are characterized without assuming nonemptiness
of `cardSet` in advance. -/
theorem f_eq_succ_iff (n k : ℕ) :
    f n = k + 1 ↔ k + 1 ∈ cardSet n ∧ k ∉ cardSet n :=
  Nat.sInf_upward_closed_eq_succ_iff (cardSet_upward n) k

/-- The conjectured equality requires both the exact geometric upper bound
and a lower-bound witness. Neither requirement is discarded by the infimum. -/
theorem f_eq_conjectured_iff (n : ℕ) :
    f n = 2 ^ (n - 2) + 1 ↔
    (∀ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 →
      NonTrilinear (pts : Set ℝ²) → HasConvexNGon n pts) ∧
    (∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) ∧
      NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n pts) := by
  rw [f_eq_succ_iff]
  simp only [cardSet, Set.mem_ofPred_eq, not_forall, exists_prop]

/-- The first instance of the conjectured formula. -/
theorem f_three : f 3 = 3 := by
  apply (f_eq_succ_iff 3 2).mpr
  constructor
  · intro pts hcard hgen
    exact Geometry.hasConvexNGon_three (by omega) hgen
  · intro h
    obtain ⟨pts, hcard, hgen, havoid⟩ := Geometry.two_point_counterexample
    exact havoid (h pts hcard hgen)

/-- The sharp quadrilateral case: every five points in general position
contain a convex quadrilateral, while four need not. -/
theorem f_four : f 4 = 5 := by
  apply (f_eq_succ_iff 4 4).mpr
  constructor
  · intro pts hcard hgen
    exact Geometry.hasConvexNGon_four (by omega) hgen
  · intro h
    obtain ⟨pts, hcard, hgen, havoid⟩ := Geometry.four_point_counterexample
    exact havoid (h pts hcard hgen)

/-- The conjectured formula is verified here for n = 3 and n = 4. -/
theorem exact_formula_three_four {n : ℕ} (hn : 3 ≤ n) (hn' : n ≤ 4) :
    f n = 2 ^ (n - 2) + 1 := by
  have hcases : n = 3 ∨ n = 4 := by omega
  rcases hcases with rfl | rfl <;> norm_num [f_three, f_four]

/-- A conditional proof interface. The universal half-subset assertion and
lower-bound witnesses remain explicit hypotheses, not proved facts. -/
theorem exact_formula_of_halfSubset (hh : Geometry.HalfSubsetProperty)
    (hl : Geometry.LowerBoundWitnesses) :
    ∀ n ≥ 3, f n = 2 ^ (n - 2) + 1 := by
  intro n hn
  apply (f_eq_conjectured_iff n).mpr
  exact ⟨Geometry.threshold_of_halfSubset hh hn, hl n hn⟩

/-- A geometric counterexample at the proposed threshold would refute the
formula. This theorem is independent of the unproved conjecture below. -/
theorem negation_of_counterexample {n : ℕ} (hn : 3 ≤ n) (pts : Finset ℝ²)
    (hcard : pts.card = 2 ^ (n - 2) + 1) (hgen : NonTrilinear (pts : Set ℝ²))
    (havoid : ¬ HasConvexNGon n pts) :
    ¬ (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) := by
  intro h
  exact havoid (((f_eq_conjectured_iff n).mp (h n hn)).1 pts hcard hgen)

/--
Let $f(n)$ be minimal such that any $f(n)$ points in $ℝ^2$, no three on a line,
contain $n$ points which form the vertices of a convex $n$-gon.
Prove that $f(n) = 2^{n-2} + 1$.
-/
theorem erdos_107 : ∀ n ≥ 3, f n = 2^(n - 2) + 1 := by
  sorry

namespace variants

end Erdos107.variants

theorem Erdos107.erdos_107.disproof : ¬ (type_of% @Erdos107.erdos_107) := sorry
