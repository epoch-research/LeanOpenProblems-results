import FormalConjecturesUtil
import Submission.Growth
import Submission.Loads
import Submission.Stages

/-!
# Erdős Problem 181

*References:*
- [erdosproblems.com/181](https://www.erdosproblems.com/181)
- [Er93] Erdős, Paul, *Some of my favorite solved and unsolved problems in graph theory*.
  Quaestiones Math. (1993), 333-350.
- [Ti22] Tikhomirov, K., *A remark on the Ramsey number of the hypercube*. arXiv:2208.14568 (2022).
-/

namespace Erdos181

open SimpleGraph

/--
Let $Q_n$ be the $n$-dimensional hypercube graph (so that $Q_n$ has $2^n$ vertices and
$n2^{n-1}$ edges). Prove that $$R(Q_n) \ll 2^n.$$
-/
theorem erdos_181 :
    ∃ C > (0 : ℝ), ∀ n : ℕ,
      (diagonalGraphRamsey (hypercube n) : ℝ) ≤ C * 2 ^ n := by
  sorry

-- TODO: Add variants of the problem.

end Erdos181

theorem Erdos181.erdos_181.disproof : ¬ (type_of% @Erdos181.erdos_181) := sorry
