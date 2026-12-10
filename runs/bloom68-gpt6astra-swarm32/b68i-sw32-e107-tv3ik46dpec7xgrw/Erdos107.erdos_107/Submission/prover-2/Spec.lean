import FormalConjecturesUtil
import Submission.Existence.HappyEnding
import Submission.Existence.FiveFour
import Submission.Existence.NineFive
import Submission.LowerBound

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

/-- The classical binomial upper bound gives a finite threshold. -/
theorem choose_mem_cardSet (n : ℕ) (hn : 2 ≤ n) :
    Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 ∈ cardSet n := by
  intro pts hcard hnt
  apply Existence.hasConvexNGon_of_card_gt_choose hn pts hnt
  omega

theorem cardSet_nonempty (n : ℕ) (hn : 2 ≤ n) : (cardSet n).Nonempty :=
  ⟨_, choose_mem_cardSet n hn⟩

theorem f_mem_cardSet (n : ℕ) (hn : 2 ≤ n) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n hn)

theorem f_le_choose (n : ℕ) (hn : 2 ≤ n) :
    f n ≤ Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 :=
  Nat.sInf_le (choose_mem_cardSet n hn)

/-- The exponential construction gives the sharp lower bound for `f`. -/
theorem lower_bound_f (n : ℕ) (hn : 2 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n :=
  Nat.succ_le_of_lt (LowerGeometry.universal_gon_card_gt hn (f_mem_cardSet n hn))

/-- The exponential lower bound and the classical binomial upper bound for `f`. -/
theorem f_bounds (n : ℕ) (hn : 2 ≤ n) :
    2 ^ (n - 2) + 1 ≤ f n ∧
      f n ≤ Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 :=
  ⟨lower_bound_f n hn, f_le_choose n hn⟩

/-- The exact threshold for a triangle is three. -/
theorem f_three : f 3 = 3 := by
  apply le_antisymm
  · simpa using f_le_choose 3 (by decide)
  · simpa using lower_bound_f 3 (by decide)

/-- The exact threshold for a convex quadrilateral is five. -/
theorem f_four : f 4 = 5 := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro pts hcard hnt
    exact Existence.hasConvexNGon_four_of_card_eq_five pts hcard hnt
  · simpa using lower_bound_f 4 (by decide)

/-- The exact threshold for a convex pentagon is nine. -/
theorem f_five : f 5 = 9 := by
  apply le_antisymm
  · apply Nat.sInf_le
    intro pts hcard hnt
    exact Existence.hasConvexNGon_five_of_card_eq_nine pts hcard hnt
  · simpa using lower_bound_f 5 (by decide)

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
