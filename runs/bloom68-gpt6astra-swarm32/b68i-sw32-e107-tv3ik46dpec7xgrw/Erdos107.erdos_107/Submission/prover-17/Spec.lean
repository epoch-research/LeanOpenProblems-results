import FormalConjecturesUtil
import Submission.PartialBounds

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

lemma cardSet_nonempty (n : ℕ) : (cardSet n).Nonempty := by
  obtain ⟨N, hN⟩ := PartialBounds.exists_universal_card n
  exact ⟨N, hN⟩

lemma f_mem_cardSet (n : ℕ) : f n ∈ cardSet n :=
  csInf_mem (cardSet_nonempty n)

lemma lower_bound (n : ℕ) (hn : 2 ≤ n) : 2 ^ (n - 2) + 1 ≤ f n := by
  exact Nat.succ_le_of_lt (LowerGeometry.universal_gon_card_gt hn (f_mem_cardSet n))

lemma classical_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    f n ≤ Nat.choose ((n - 2) + (n - 2)) (n - 2) + 1 := by
  exact csInf_le (OrderBot.bddBelow _) (PartialBounds.classical_upper_bound n hn)

lemma f_three : f 3 = 3 := by
  have hlo := lower_bound 3 (by omega)
  have hhi := classical_upper_bound 3 (by omega)
  norm_num at hlo hhi
  omega

lemma exact_bound_iff_sharp_upper :
    (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1) ↔
      ∀ n ≥ 3, 2 ^ (n - 2) + 1 ∈ cardSet n := by
  constructor
  · intro h n hn
    rw [← h n hn]
    exact f_mem_cardSet n
  · intro h n hn
    apply le_antisymm
    · exact csInf_le (OrderBot.bddBelow _) (h n hn)
    · exact lower_bound n (by omega)

lemma failure_iff_counterexample :
    (¬ (∀ n ≥ 3, f n = 2 ^ (n - 2) + 1)) ↔
      ∃ n ≥ 3, ∃ pts : Finset ℝ², pts.card = 2 ^ (n - 2) + 1 ∧
        NonTrilinear (pts : Set ℝ²) ∧ ¬ HasConvexNGon n (pts : Set ℝ²) := by
  rw [exact_bound_iff_sharp_upper]
  simp only [cardSet, Set.mem_ofPred_eq]
  push Not
  rfl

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
