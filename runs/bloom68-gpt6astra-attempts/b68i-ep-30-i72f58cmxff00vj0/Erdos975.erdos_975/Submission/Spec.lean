import FormalConjecturesUtil
import Submission.LinearProgressions
import Submission.MiddleReduction
import Submission.RootMean.QuadraticMean
import Submission.RootMean.PositiveLowerBound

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

/-- The conjecture is proved for all degree-one polynomials, without a monicity
assumption. The explicit constant is the totient of the positive slope divided
by that slope. This does not assert the result in higher degrees. -/
theorem erdos_975_of_natDegree_eq_one (f : ℤ[X]) (hdeg : f.natDegree = 1)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  exact GeneralLinear975.erdos_975_degree_one f hdeg hirr hpos

/-- In degree greater than two, once the positive small-divisor asymptotic is
available, the conjecture is equivalent to existence of a finite limit for the
middle-divisor mass. The latter existence is not proved here. -/
theorem erdos_975_iff_middle_limit (f : ℤ[X]) (hdeg : 2 < f.natDegree)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (k : ℝ) (hk : 0 < k)
    (hsmall : Tendsto
      (fun x : ℝ ↦ MiddleReduction975.smallSum f x / (x * log x)) atTop (𝓝 k)) :
    (∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
      (∃ m : ℝ, Tendsto
        (fun x : ℝ ↦ MiddleReduction975.middleSum f x / (x * log x)) atTop (𝓝 m)) := by
  exact MiddleReduction975.exists_positive_limit_iff_middle f hdeg hpos k hk hsmall

/-- The conjecture is proved for every eventually positive irreducible integer
quadratic. The constant is twice the positive logarithmic congruence-root mean. -/
theorem erdos_975_of_natDegree_eq_two (f : ℤ[X]) (hdeg : f.natDegree = 2)
    (hirr : Irreducible f) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  exact RootMean975.erdos_975_degree_two f hdeg hirr hpos

/-- All nonconstant cases of degree at most two are proved. -/
theorem erdos_975_of_natDegree_le_two (f : ℤ[X]) (hnonconstant : f.natDegree ≠ 0)
    (hdeg : f.natDegree ≤ 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  have hcases : f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  rcases hcases with h | h
  · exact erdos_975_of_natDegree_eq_one f h hirr hpos
  · exact erdos_975_of_natDegree_eq_two f h hirr hpos

/-- The higher-degree reduction with the small-divisor asymptotic fully
discharged. Only convergence of the middle-divisor mass remains unproved. -/
theorem erdos_975_iff_middle_limit_of_irreducible (f : ℤ[X])
    (hdeg : 2 < f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
      (∃ m : ℝ, Tendsto
        (fun x : ℝ ↦ MiddleReduction975.middleSum f x / (x * log x)) atTop (𝓝 m)) := by
  obtain ⟨k, hk, hsmall⟩ := RootMean975.exists_pos_smallSum_mean hirr (by omega) hpos
  exact erdos_975_iff_middle_limit f hdeg hpos k hk hsmall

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
