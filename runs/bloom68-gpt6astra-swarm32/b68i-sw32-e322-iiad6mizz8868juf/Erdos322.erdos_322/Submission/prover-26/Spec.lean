import FormalConjecturesUtil
import Submission.Cubic
import Submission.Subpower

/-!
# Erdős Problem 322

*References:*
- [erdosproblems.com/322](https://www.erdosproblems.com/322)
- [Er36] Erdős, Paul, *On the Representation of an Integer as the Sum of k k-th Powers*. J. London
  Math. Soc. (1936), 133-136.
- [Er65b] Erdős, Paul, *Some recent advances and current problems in number theory*. Lectures on
  Modern Mathematics, Vol. III (1965), 196-244.
- [Gu04] Guy, Richard K., *Unsolved problems in number theory*. (2004), xviii+437.
- [Ma36] Mahler, Kurt, *Note on Hypothesis K of Hardy and Littlewood*. J. London Math. Soc. (1936),
  136-138.
-/

namespace Erdos322

/-- For `k ≥ 3`, the number of ordered representations of `n` as a sum of `k` many `k`th
powers of positive integers. The bases can be restricted to the interval from `1` to `n`,
since `x ≤ x ^ k` for positive `x`. -/
def representationCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Fin (n + 1))).filter
    (fun a ↦ (∀ i, 0 < (a i : ℕ)) ∧ ∑ i, (a i : ℕ) ^ k = n)).card

/-- The cubic instance follows from Mahler's explicit family. -/
theorem cubic_case : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  simpa only [representationCount, Mahler.count] using Mahler.cubic_conjecture

/-- With the cubic case checked, the remaining assertion is precisely the tail `k ≥ 4`. -/
theorem reduction_to_four_and_above :
    (∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    (∀ k : ℕ, 4 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) := by
  constructor
  · intro h k hk
    exact h k (by omega)
  · intro h k hk
    by_cases h3 : k = 3
    · subst k
      exact cubic_case
    · exact h k (by omega)

/-- The negation is exactly a uniform subpower bound in a degree at least four. -/
theorem negation_iff_subpower_degree :
    (¬ ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    ∃ k : ℕ, 4 ≤ k ∧ ∀ ε > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ n : ℕ, 1 ≤ n → (representationCount k n : ℝ) ≤ C * (n : ℝ) ^ ε := by
  rw [reduction_to_four_and_above]
  exact SubpowerCriterion.not_all_spikes_iff representationCount 4

/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
