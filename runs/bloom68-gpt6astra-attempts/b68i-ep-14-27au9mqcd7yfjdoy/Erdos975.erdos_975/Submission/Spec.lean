import FormalConjecturesUtil
import Submission.Reduction
import Submission.BalancedCriterion
import Submission.RootGcdStratification
import Submission.BoundedLimits
import Submission.ManyShiftDivisibility
import Submission.LogarithmicRenewal

/-!
# Erdős Problem 975

*References:*
 - [erdosproblems.com/975](https://www.erdosproblems.com/975)
 - [Va39] van der Corput, J. G., Une in\'egalit\'e{} relative au nombre des diviseurs. Nederl. Akad. Wetensch., Proc. (1939), 547--553.
 - [Er52b] Erd\"os, P., On the sum {$\sum^x_{k=1} d(f(k))$}. J. London Math. Soc. (1952), 7--15.
 - [Ho63] Hooley, Christopher, On the number of divisors of a quadratic polynomial. Acta Math. (1963), 97--114.
 - [Mc95] McKee, James, On the average number of divisors of quadratic polynomials. Math. Proc. Cambridge Philos. Soc. (1995), 389--392.
 - [Mc97] McKee, James, A note on the number of divisors of quadratic polynomials. (1997), 275--281.
 - [Mc99] McKee, James, The average number of divisors of an irreducible quadratic polynomial. Math. Proc. Cambridge Philos. Soc. (1999), 17--22.
 - [T] T. Tao, Erdos' divisor bound, https://terrytao.wordpress.com/2011/07/23/erdos-divisor-bound/
-/

open Filter Real Polynomial
open scoped ArithmeticFunction.sigma Topology

namespace Erdos975

/-- Sum of $\tau(f(n))$ from `0` to `⌊x⌋` for a polynomial $f \in \mathbb{Z}[X]$.

Here $\tau$ is the divisor counting function, which is `σ 0` in mathlib.
Also, for simplicity, we use `Nat.floor` to convert rational values to natural numbers, instead of
dealing with negative values. -/
noncomputable def Erdos975Sum (f : ℤ[X]) (x : ℝ) : ℝ :=
  ∑ n ≤ ⌊x⌋₊, σ 0 ⌊f.eval ↑n⌋₊

/-- The conjectured limit for every admissible polynomial of degree one. -/
theorem erdos_975_degree_one (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  simpa only [Erdos975Sum, ← LinearCase.polynomialSum_eq] using
    LinearCase.degree_one_exists_positive_limit f hdeg hirr hpos

/-- The conjectured limit for every admissible quadratic polynomial. -/
theorem erdos_975_degree_two (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hirr : Irreducible f) (hpos : ∀ᶠ n in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  simpa only [Erdos975Sum, ← LinearCase.polynomialSum_eq] using
    QuadraticCase.degree_two_exists_positive_limit f hdeg hirr hpos

/-- The explicit constant for the standard quadratic example. -/
theorem erdos_975_X_sq_add_one :
    Tendsto (fun x ↦ Erdos975Sum (X ^ 2 + 1) x / (x * log x)) atTop (𝓝 (3 / π)) := by
  simpa only [Erdos975Sum, ← LinearCase.polynomialSum_eq] using
    QuadraticCase.X_sq_add_one_limit

/-- The all-degree order upper bound; this does not assert convergence. -/
theorem erdos_975_upper_bound (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop, Erdos975Sum f x / (x * log x) ≤ C := by
  simpa only [Erdos975Sum, ← LinearCase.polynomialSum_eq] using
    BoundedLimits.polynomialSum_eventually_bounded f hirr (Nat.pos_of_ne_zero hdeg)

/-- Every admissible polynomial has a positive finite subsequential limit.
Uniqueness of the limiting value is not asserted. -/
theorem erdos_975_subsequence (f : ℤ[X]) (hdeg : f.natDegree ≠ 0)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => Erdos975Sum f (φ n : ℝ) /
        ((φ n : ℝ) * log (φ n))) atTop (𝓝 c) := by
  simpa only [Erdos975Sum, ← LinearCase.polynomialSum_eq] using
    BoundedLimits.polynomialSum_exists_positive_subsequence f hirr
      (Nat.pos_of_ne_zero hdeg) hpos

/--
For an irreducible polynomial $f \in \mathbb{Z}[x]$ with $f(n) \ge 1$ for sufficiently large $n$,
does there exists a constant $c = c(f) > 0$ such that
$\sum_{n \le x} \tau(f(n)) \approx c \cdot x \log x$?

Note that it is unclear whether the polynomial should have integer coefficients or merely be
integer-valued. We assume the former. -/
theorem erdos_975 : 
    ∀ f : ℤ[X], f.natDegree ≠ 0 → Irreducible f → (∀ᶠ n in atTop, 1 ≤ f.eval n) →
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  sorry

end Erdos975

theorem Erdos975.erdos_975.disproof : ¬ (type_of% @Erdos975.erdos_975) := sorry
