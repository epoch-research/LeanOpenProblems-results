import FormalConjecturesUtil
import Submission.LowerConstruction
import Submission.HappyEnding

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

/-- The happy-ending theorem ensures that the threshold set is nonempty. -/
theorem cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty :=
  ESHappyEnding.exists_happy_ending n

/-- A threshold for exactly `N` points also applies to larger point sets. -/
theorem cardSet_upward_closed (n N M : ℕ) (hNM : N ≤ M)
    (hN : N ∈ cardSet n) : M ∈ cardSet n := by
  intro pts hcard hnt
  obtain ⟨s, hs, hscard⟩ := Finset.exists_subset_card_eq (hcard ▸ hNM)
  obtain ⟨t, htcard, hts, htc⟩ := hN s hscard (hnt.mono hs)
  exact ⟨t, htcard, hts.trans hs, htc⟩

/-- The natural-number infimum is itself a genuine geometric threshold. -/
theorem f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  Nat.sInf_mem (cardSet_nonempty n)

/-- The classical construction excludes the proposed threshold minus one. -/
theorem power_not_mem_cardSet (n : ℕ) (hn : 3 ≤ n) :
    2 ^ (n - 2) ∉ cardSet n := by
  obtain ⟨pts, hcard, hnt, hno⟩ := ESLower.exists_lower_construction n hn
  exact fun h => hno (h pts hcard hnt)

/-- The classical Erdős–Szekeres lower bound for the function in this problem. -/
theorem lower_bound (n : ℕ) (hn : 3 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  by_contra h
  have hle : f n ≤ 2 ^ (n - 2) := by omega
  exact power_not_mem_cardSet n hn
    (cardSet_upward_closed n (f n) _ hle (f_mem_cardSet n))

/-- With the lower bound proved, equality is precisely the sharp upper bound. -/
theorem sharp_iff (n : ℕ) (hn : 3 ≤ n) :
    f n = 2 ^ (n - 2) + 1 ↔ 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro he
    rw [← he]
    exact f_mem_cardSet n
  · intro h
    exact Nat.le_antisymm (Nat.sInf_le h) (lower_bound n hn)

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
