import FormalConjecturesUtil
import Submission.Reduction
import Submission.Upper
import Submission.Converse
import Submission.Unbounded
import Submission.Growth
import Submission.FixedExponent
import Submission.PrimePairCertificate
import Submission.SievePool
import Submission.RoughPrimePartition

/-!
# Erdős Problem 821

*References:*
- [erdosproblems.com/821](https://www.erdosproblems.com/821)
- [BaHa98] Baker, R. C. and Harman, G., Shifted primes without large prime factors. Acta Arith.
  (1998), 331--361.
- [Er35b] Erdős, P., On the normal number of prime factors of $p-1$ and some related problems
  concerning Euler's $\varphi$-function. Quart. J. Math. (1935), 205-213.
- [Er74b] Erdős, P., Remarks on some problems in number theory. Math. Balkanica (1974), 197-202.
- [Li22] J. D. Lichtman, Primes in arithmetic progressions to large moduli and shifted primes
  without large prime factors. arXiv:2211.09641 (2022).
- [LuPo11] Luca, Florian and Pollack, Paul, An arithmetic function arising from {C}armichael's
  conjecture. J. Théor. Nombres Bordeaux (2011), 697--714.
-/

open Nat Filter

namespace Erdos821

/--
Let $g(n)$ count the number of $m$ such that $\phi(m)=n$.
-/
noncomputable def g (n : ℕ) : ℕ :=
  { m : ℕ | totient m = n }.ncard

/-- Every fixed lower bound on totient multiplicity is exceeded infinitely often.
This is weaker than the near-linear power bound in the conjecture. -/
theorem infinite_multiplicity_gt (K : ℕ) : {n : ℕ | K < g n}.Infinite := by
  exact Erdos821Unbounded.infinite_multiplicity_gt K

/-- An unconditional subpower lower bound for infinitely many targets.
This does not assert the near-linear power bound in the conjecture. -/
theorem infinite_subpower_multiplicity :
    {n : ℕ | Real.exp ((Real.log 2 / 16) * Real.log (n : ℝ) /
      Real.log (Real.log (n : ℝ))) < (g n : ℝ)}.Infinite := by
  exact Erdos821Growth.infinite_exp_log_div_log_log

/-- The part of the conjecture with `ε ≥ 1` follows from infinitely many primes. -/
theorem infinite_large_multiplicity_of_one_le (ε : ℝ) (hε : 1 ≤ ε) :
    {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact Erdos821Criterion.infinite_of_one_le ε hε

/-- A precise finite-set prime-distribution hypothesis sufficient for the full
conjecture. This theorem does not assert that the hypothesis holds. -/
theorem erdos_821_of_smooth_prime_supply
    (h : Erdos821Reduction.SmoothPrimeSupply) :
    ∀ ε > (0 : ℝ), {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite := by
  exact Erdos821Reduction.conjecture_of_smooth_prime_supply h

/-- The finite-set smooth-prime supply condition is also necessary. This is an
equivalence, not a proof of either side. -/
theorem erdos_821_iff_smooth_prime_supply :
    (∀ ε > (0 : ℝ), {n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε)}.Infinite) ↔
      Erdos821Reduction.SmoothPrimeSupply := by
  exact Erdos821Converse.conjecture_iff_smooth_prime_supply

/--
Is it true that, for every $\epsilon>0$, there exist infinitely many $n$ such that
$g(n) > n^{1-\epsilon}$?
-/
theorem erdos_821 :
    ∀ ε > (0 : ℝ), { n : ℕ | (g n : ℝ) > (n : ℝ) ^ (1 - ε) }.Infinite := by
  sorry

end Erdos821

theorem Erdos821.erdos_821.disproof : ¬ (type_of% @Erdos821.erdos_821) := sorry
