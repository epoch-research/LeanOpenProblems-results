import FormalConjecturesUtil
import Submission.Cubic
import Submission.Unbounded
import Submission.Logarithmic
import Submission.Polylogarithmic
import Submission.Reduction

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

/-- Mahler's construction proves the conjectured growth when `k = 3`.
This auxiliary result does not settle any of the cases `k ≥ 4`. -/
theorem cubic_case :
    ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount 3 n}.Infinite := by
  simpa only [representationCount, Erdos322Cubic.representationCount] using
    Erdos322Cubic.erdos_322_cubic

/-- For each degree at least two, the counts are unbounded at arbitrarily large
integers. This does not assert polynomial growth in `n`. -/
theorem counts_unbounded (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    ∃ n > R, R < representationCount k n := by
  simpa only [representationCount, Erdos322Cubic.representationCount] using
    Erdos322Unbounded.representationCount_unbounded_above k hk R

/-- Every fixed count threshold is exceeded infinitely often. The threshold here
is constant, unlike the threshold `n ^ c` in the conjecture. -/
theorem constant_threshold_infinite (k : ℕ) (hk : 2 ≤ k) (R : ℕ) :
    {n : ℕ | R < representationCount k n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n, hn, hcount⟩ := counts_unbounded k hk (max M R)
  exact ⟨n, lt_of_le_of_lt (le_max_right M R) hcount,
    lt_of_le_of_lt (le_max_left M R) hn⟩

/-- A quantitative lower bound valid in every degree at least two.
The logarithm in this auxiliary result is weaker than the positive power
required by `erdos_322`. -/
theorem logarithmic_growth (k : ℕ) (hk : 2 ≤ k) :
    ∃ c > (0 : ℝ),
      {n : ℕ | c * Real.log (n : ℝ) < representationCount k n}.Infinite := by
  simpa only [representationCount, Erdos322Cubic.representationCount] using
    Erdos322Logarithmic.representationCount_logarithmic_infinite k hk

/-- Every fixed power of the logarithm is exceeded infinitely often.
This still does not imply the positive-power bound in `erdos_322`. -/
theorem polylogarithmic_growth (k : ℕ) (hk : 2 ≤ k) (A : ℕ) :
    {n : ℕ | (Real.log (n : ℝ)) ^ A < representationCount k n}.Infinite := by
  simpa only [representationCount, Erdos322Cubic.representationCount] using
    Erdos322Polylogarithmic.representationCount_gt_log_pow_infinite k hk A

/-- Exact upper-bound alternative after excluding the proved cubic case.
This equivalence does not establish either side. -/
theorem negation_iff_eventual_bound :
    ¬ (∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite) ↔
    ∃ k : ℕ, 4 ≤ k ∧ ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (representationCount k n : ℝ) ≤ (n : ℝ) ^ c := by
  simpa only [Erdos322Reduction.PowerGrowth,
    Erdos322Reduction.EventualSubpolynomial, representationCount,
    Erdos322Cubic.representationCount] using
    Erdos322Reduction.neg_all_powerGrowth_iff

/--
Let $k\geq 3$ and $A\subset \mathbb{N}$ be the set of $k$th powers. What is the order of growth of $1_A^{(k)}(n)$, i.e. the number of representations of $n$ as the sum of $k$ many $k$th powers? Does there exist some $c>0$ and infinitely many $n$ such that $$1_A^{(k)}(n) >n^c?$$
-/
theorem erdos_322 : 
    ∀ k : ℕ, 3 ≤ k → ∃ c > (0 : ℝ),
      {n : ℕ | (n : ℝ) ^ c < representationCount k n}.Infinite := by
  sorry

end Erdos322

theorem Erdos322.erdos_322.disproof : ¬ (type_of% @Erdos322.erdos_322) := sorry
