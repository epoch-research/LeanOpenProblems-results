import FormalConjecturesUtil
import Submission.UpperExistence
import Submission.Pentagon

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

/-- A finite forcing threshold exists for every target size. -/
theorem cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty :=
  Erdos107Certificate.UpperExistence.cardSet_nonempty n

/-- The infimum in the problem is an actual forcing threshold. -/
theorem f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- The classical construction proves the sharp lower half of the conjecture. -/
theorem f_lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n :=
  Erdos107Certificate.UpperExistence.power_add_one_le_f n hn

/-- A verified, nonsharp upper bound; this does not prove the conjectured equality. -/
theorem f_nonsharp_upper_bound (n : ℕ) :
    f n ≤ Erdos107Certificate.UpperExistence.upperBound n :=
  Erdos107Certificate.UpperExistence.f_le_upperBound n

theorem f_three : f 3 = 3 := Erdos107Certificate.BaseCases.f_three

theorem f_four : f 4 = 5 := Erdos107Certificate.BaseCases.f_four

theorem f_five : f 5 = 9 := Erdos107Certificate.Pentagon.f_five

/-- The conjectured equality holds through the pentagon case. -/
theorem formula_through_five (n : ℕ) (hn : 3 ≤ n) (hn' : n ≤ 5) :
    f n = 2 ^ (n - 2) + 1 := by
  interval_cases n <;> norm_num [f_three, f_four, f_five]

/-- With the lower bound established, exactly the sharp upper bound remains. -/
theorem conjecture_iff_sharp_upper_bound :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∀ n ≥ 3, 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h n hn
    rw [← h n hn]
    exact f_mem_cardSet n
  · intro h n hn
    exact le_antisymm (Nat.sInf_le (h n hn)) (f_lower_bound n hn)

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
