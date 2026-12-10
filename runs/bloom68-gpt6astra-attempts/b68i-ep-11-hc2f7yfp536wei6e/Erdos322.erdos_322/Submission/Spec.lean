import FormalConjecturesUtil
import Submission.Partial
import Submission.Logarithmic
import Submission.QuarticRigidity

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

/-- Mahler's cubic special case, proved independently of the conjecture. -/
theorem cubic_case : ∃ c > (0 : ℝ),
    {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  exact Erdos322Aux.cubic_case

/-- Every fixed threshold is exceeded infinitely often. This does not assert a
fixed positive-power lower bound. -/
theorem representationCount_infinite (k : ℕ) (hk : 2 ≤ k) (M : ℕ) :
    {n : ℕ | M < representationCount k n}.Infinite := by
  exact Erdos322Aux.representationCount_infinite k hk M

/-- A quantitative partial result: a positive multiple of `log n` is exceeded
infinitely often for every `k ≥ 2`. This is weaker than the conjecture. -/
theorem logarithmic_case (k : ℕ) (hk : 2 ≤ k) :
    ∃ A > (0 : ℝ),
      {n : ℕ | A * Real.log (n : ℝ) < (representationCount k n : ℝ)}.Infinite := by
  exact Erdos322Aux.logarithmic_for_all_k_ge_two k hk

/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
