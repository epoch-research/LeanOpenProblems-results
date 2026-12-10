import FormalConjecturesUtil
import Submission.IdentityCase
import Submission.LinearCase
import Submission.PolynomialReduction
import Submission.QuadraticCase
import Submission.ResidualTransfer
import Submission.PositiveLowerBound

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

/-- The floor convention does not change the convergence question: it is
exactly the convergence of the normalized partial sums at natural arguments. -/
theorem Erdos975Sum_limit_iff_nat (f : ℤ[X]) (c : ℝ) :
    Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) ↔
      Tendsto
        (fun N : ℕ ↦
          (∑ n ≤ N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) /
            ((N : ℝ) * log (N : ℝ)))
        atTop (𝓝 c) :=
  tendsto_floor_normalized_iff
    (fun N ↦ ∑ n ≤ N, (σ 0 ⌊f.eval (n : ℤ)⌋₊ : ℝ)) c

/-- The normalized divisor sum stays above a positive constant eventually,
without any assumption that the full sum has a limit. -/
theorem Erdos975Sum_positive_lower_bound (f : ℤ[X])
    (hdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ a > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      a ≤ Erdos975Sum f x / (x * log x) := by
  simpa only [Erdos975Sum] using
    exists_pos_eventually_le_divisor_mean f hirr (Nat.pos_of_ne_zero hdeg) hpos

/-- Any finite limit in the conjecture's exact normalization is positive. -/
theorem Erdos975Sum_limit_pos (f : ℤ[X])
    (hdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) (c : ℝ)
    (hc : Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) :
    0 < c := by
  exact divisor_mean_limit_pos f hirr (Nat.pos_of_ne_zero hdeg) hpos c hc

/-- In every degree, positivity is automatic once existence of a finite
limit is established. This equivalence does not assert existence. -/
theorem Erdos975Sum_exists_limit_iff_exists_pos_limit (f : ℤ[X])
    (hdeg : f.natDegree ≠ 0) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c : ℝ, Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
    ∃ c > (0 : ℝ), Tendsto (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, Erdos975Sum_limit_pos f hdeg hirr hpos c hc, hc⟩
  · rintro ⟨c, _, hc⟩
    exact ⟨c, hc⟩

/-- The identity-polynomial case, with the positive constant `1`. -/
theorem Erdos975Sum_X_limit :
    Tendsto (fun x ↦ Erdos975Sum (X : ℤ[X]) x / (x * log x)) atTop (𝓝 1) := by
  simpa only [Erdos975Sum] using identity_polynomial_real_asymptotic

/-- The conjecture holds unconditionally for all degree-one polynomials. -/
theorem Erdos975Sum_limit_of_natDegree_eq_one (f : ℤ[X])
    (hdeg : f.natDegree = 1) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  simpa only [Erdos975Sum] using divisor_limit_of_natDegree_eq_one f hdeg hirr hpos

/-- The conjecture holds unconditionally for all degree-two polynomials. -/
theorem Erdos975Sum_limit_of_natDegree_eq_two (f : ℤ[X])
    (hdeg : f.natDegree = 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  simpa only [Erdos975Sum] using divisor_limit_of_natDegree_eq_two f hdeg hirr hpos

/-- The full conjecture for the degrees at most two. -/
theorem Erdos975Sum_limit_of_natDegree_le_two (f : ℤ[X])
    (hdeg : f.natDegree ≠ 0) (hle : f.natDegree ≤ 2) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    ∃ c > (0 : ℝ), Tendsto
      (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c) := by
  have hcases : f.natDegree = 1 ∨ f.natDegree = 2 := by omega
  rcases hcases with h | h
  · exact Erdos975Sum_limit_of_natDegree_eq_one f h hirr hpos
  · exact Erdos975Sum_limit_of_natDegree_eq_two f h hirr hpos

/-- In higher degrees, the root-density hypotheses are automatic. The only
remaining limit is that of the intrinsic middle-divisor contribution. -/
theorem Erdos975Sum_exists_pos_limit_iff_middle_of_irreducible (f : ℤ[X])
    (hdeg : 2 < f.natDegree) (hirr : Irreducible f)
    (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) :
    (∃ c > (0 : ℝ), Tendsto
      (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
    ∃ B : ℝ, Tendsto
      (fun N : ℕ ↦ polynomialMiddleSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 B) := by
  simp_rw [Erdos975Sum_limit_iff_nat]
  exact polynomial_positive_limit_iff_middle_of_irreducible f hirr hdeg hpos

/-- Conditional reduction of the exact conjecture limit in degree greater than
two. The root-mean hypotheses evaluate the small divisors; existence of a
finite normalized middle-divisor limit is precisely the remaining issue. -/
theorem Erdos975Sum_exists_pos_limit_iff_middle (f : ℤ[X])
    (hdeg : 2 < f.natDegree) (hpos : ∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n)
    (A : ℝ) (hA : 0 < A)
    (hH : Tendsto
      (fun N : ℕ ↦ residueHarmonicSum (polynomialDivisibility f) N / log (N : ℝ))
      atTop (𝓝 A))
    (hR : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      residueSum (polynomialDivisibility f) N ≤ C * (N : ℝ)) :
    (∃ c > (0 : ℝ), Tendsto
      (fun x ↦ Erdos975Sum f x / (x * log x)) atTop (𝓝 c)) ↔
    ∃ B : ℝ, Tendsto
      (fun N : ℕ ↦ polynomialMiddleSum f N / ((N : ℝ) * log (N : ℝ)))
      atTop (𝓝 B) := by
  simp_rw [Erdos975Sum_limit_iff_nat]
  exact polynomial_positive_limit_iff_middle f hdeg hpos A hA hH hR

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
