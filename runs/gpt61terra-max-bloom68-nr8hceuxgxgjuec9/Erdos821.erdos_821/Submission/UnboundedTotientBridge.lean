import Submission.UnboundedTotient
import Submission.Spec

/-!
# Bridge to the original count in Erdős Problem 821

This file imports `Spec` only to refer to `Erdos821.g`, the same transparent
fiber count as `Erdos821.fiberCount`. None of these proofs uses either of the
unproved declarations in `Spec`. Unbounded multiplicity alone does **not**
prove the near-linear lower bounds of the original problem.
-/

namespace Erdos821

/-- The original count `g` reaches at least `2^(k+1)` arbitrarily far out. -/
theorem unbounded_g_pow_succ (k N : ℕ) : ∃ n > N, 2 ^ (k + 1) ≤ g n := by
  change ∃ n > N, 2 ^ (k + 1) ≤ fiberCount n
  exact Unbounded.exists_large_fiber_pow_succ k N

/-- For every `k` and `N`, the original count `g` is at least `2^k` at some
`n > N`. -/
theorem unbounded_g_pow (k N : ℕ) : ∃ n > N, 2 ^ k ≤ g n := by
  change ∃ n > N, 2 ^ k ≤ fiberCount n
  exact Unbounded.exists_large_fiber_pow k N

/-- The original count `g` exceeds any prescribed bound at arbitrarily large
arguments. -/
theorem unbounded_g (M N : ℕ) : ∃ n > N, M < g n := by
  change ∃ n > N, M < fiberCount n
  exact Unbounded.exists_large_fiber M N

/-- For each fixed bound, infinitely many original totient fibers exceed it. -/
theorem infinite_g_superlevel (M : ℕ) : {n : ℕ | M < g n}.Infinite := by
  change {n : ℕ | M < fiberCount n}.Infinite
  exact Unbounded.infinite_large_fibers M

/-- Infinitely many fibers satisfy an explicit super-polylogarithmic bound. -/
theorem infinite_g_exponential :
    {n : ℕ | Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
      (g n : ℝ)}.Infinite := by
  change {n : ℕ | Real.exp ((Real.log 2 / 8) * Real.log n / Real.log (Real.log n)) ≤
      (fiberCount n : ℝ)}.Infinite
  exact Unbounded.infinite_fibers_exponential

/-- Every fixed positive power of the logarithm is exceeded infinitely often. -/
theorem g_exceeds_every_log_power :
    ∀ A > (0 : ℝ), {n : ℕ | (g n : ℝ) > (Real.log n) ^ A}.Infinite := by
  change ∀ A > (0 : ℝ),
    {n : ℕ | (fiberCount n : ℝ) > (Real.log n) ^ A}.Infinite
  exact Unbounded.fiberCount_exceeds_every_log_power

#print axioms Erdos821.infinite_g_exponential
#print axioms Erdos821.g_exceeds_every_log_power
#print axioms Erdos821.unbounded_g_pow_succ
#print axioms Erdos821.unbounded_g_pow
#print axioms Erdos821.unbounded_g
#print axioms Erdos821.infinite_g_superlevel

end Erdos821
