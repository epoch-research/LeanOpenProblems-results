import FormalConjecturesUtil
import Submission.FiniteExistence
import Submission.ClassicalUpperBound
import Submission.SmallCases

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

/-- Finite Erdős--Szekeres existence makes the defining set nonempty. -/
theorem cardSet_nonempty (n : ℕ) (hn : 3 ≤ n) : (cardSet n).Nonempty :=
  Erdos107FiniteExistence.admissible_nonempty n hn

/-- The classical exponential lower bound, with a fully realized planar construction. -/
theorem lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n :=
  Erdos107FiniteExistence.sharp_numeric_lower_bound n hn

/-- A non-optimal but finite upper bound for the specified minimum. -/
theorem finite_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ Erdos107FiniteExistence.tripleRamseyBound n := by
  exact Nat.sInf_le (Erdos107FiniteExistence.hasConvexNGon_of_card n hn)

/-- The classical binomial upper bound for the specified minimum. -/
theorem binomial_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    f n ≤ (2 * n - 4).choose (n - 2) + 1 :=
  Erdos107ClassicalUpperBound.classical_numeric_upper_bound n hn

/-- The sharp value for triangles. -/
theorem f_three : f 3 = 3 := Erdos107SmallCases.minimum_three

/-- The sharp value for quadrilaterals. -/
theorem f_four : f 4 = 5 := Erdos107SmallCases.minimum_four

/-- The sharp upper bound is the sole remaining assertion needed for the conjecture. -/
theorem equality_iff_sharp_upper (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h
    rw [← h]
    exact Nat.sInf_mem (cardSet_nonempty n hn)
  · intro h
    exact le_antisymm (Nat.sInf_le h) (lower_bound n hn)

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
