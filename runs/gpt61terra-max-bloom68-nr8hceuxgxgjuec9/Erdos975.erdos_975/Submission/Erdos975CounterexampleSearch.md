# Independent counterexample search for Erdős 975

## Outcome

No counterexample to the exact statement in `Spec.lean` was found, and no Lean disproof is claimed. In particular, the cited bounds rule out divergence to infinity; they do **not** rule out a bounded, nonconvergent oscillation. This note distinguishes cited mathematics from results actually checked in Lean.

## Published bounds and a rejected factorization candidate

Gao--Zhao, arXiv:1812.07863, `/corpus/src/1812.07863/divisormean_017.tex`, lines 117--123, explicitly report Erdős's bound

\[
  \sum_{1\le n\le x}\tau(|f(n)|)\asymp_f x\log x
\]

for nonconstant irreducible integer polynomials (zeros are omitted as usual). The same result and the status of higher degrees are described in Dudek--Pańkowski--Scharaschkin, arXiv:1806.01404, `/corpus/src/1806.01404/1806.01404.tex`, lines 30--40. The formal hypotheses imply that `f` is primitive, irreducible over `Q`, and has positive leading coefficient; hence all but finitely many values are positive. Therefore this bound applies to the exact formal sum, with the exceptional truncations and `n=0` affecting at most a constant. Its normalized value lies, eventually, in a compact interval bounded away from zero. In particular no admissible polynomial can force the normalized sum to `+∞` or to zero. These estimates are cited mathematical results, **not** Lean theorems in this note.

A concrete divergent but **inadmissible** control is `g(X)=X²−1`. Dudek, arXiv:1507.08893, `/corpus/src/1507.08893/AverageDivisors.tex`, Theorem 1, proves

\[
 \sum_{2\le n\le x}\tau(n^2-1)\sim(6/\pi^2)x(\log x)^2.
\]

It has the requested degree and eventual positivity, but `g=(X−1)(X+1)` is reducible. The nearby admissible `X²+1` instead has normalized limit `3/π`, by the theorem stated in Lapkova, arXiv:1704.02498, `/corpus/src/1704.02498/1704.02498.tex`, lines 61--70. Both polynomials' admissibility/nonadmissibility assertions are checked in Lean, but neither analytic asymptotic is formalized here.

## A cyclotomic test and its local factors

Consider the genuinely admissible quartic

\[
 f(X)=\Phi_5(X)=X^4+X^3+X^2+X+1.
\]

Let `rho(q)` count its roots modulo `q`. For `p != 5`, the roots modulo `p` are exactly the nontrivial fifth roots of unity, and they are simple. Thus Hensel's lemma gives, for every `j>=1`,

\[
 \rho(p^j)=\begin{cases}4,&p\equiv1\pmod5,\\0,&p\not\equiv1\pmod5.\end{cases}
\]

For `p=5`, a direct mod-25 calculation gives `rho(5)=1` and `rho(5^j)=0` for `j>=2`: if `n=1+5t`, then `Phi_5(n)=5 (mod 25)`. The Lean file checks admissibility, the exact root count modulo each good prime, separability at every good prime, the prime-factor congruence, and the bad-prime mod-5 and mod-25 statements. The passage from separability to root counts modulo all higher powers is the ordinary mathematical Hensel lemma, not a Lean theorem in the file.

The local factors give the positive constant

\[
 C=\frac{24}{25}
 \lim_{z\to\infty}
 \prod_{\substack{p\le z\\p\equiv1\, (5)}}\!\left(1+\frac3p\right)
 \prod_{\substack{p\le z\\p\ne5,\ p\not\equiv1\, (5)}}\!\left(1-\frac1p\right)>0.
\]

The prime products are taken in increasing-prime order. The prime-number theorem in the four reduced classes modulo 5 gives `sum_{p<=z} rho(p)/p = log log z + O(1)` and makes the displayed product converge positively. The fact that prime factors are restricted to the sparse class `1 mod 5` is exactly compensated by the four roots there; it does not by itself create a higher logarithmic exponent.

More precisely, Ford--Qian, arXiv:1910.02832, `/corpus/src/1910.02832/1910.02832.tex`, Lemmas 2.1--2.2 (lines 278--300), gives a positive root mean with a power-saving remainder. Partial summation and residue-class counting imply that the number `A(x)` of pairs `1<=n<=x, d<=x, d|f(n)` satisfies

\[
 A(x)=C x\log x+O(x).
\]

For `n>sqrt(x)`, `f(n)>x²`, so each counted divisor `d<=x` has a distinct complementary divisor above `x`. The `O(sqrt(x))` earlier inputs have total divisor contribution `o(x)` by the elementary divisor bound. Hence, unconditionally,

\[
 \liminf_{x\to\infty}\frac{\sum_{n\le x}\tau(f(n))}{x\log x}\ge 2C>0.
\]

Together with Erdős's upper bound this leaves only a bounded nonconvergent oscillation as a potential way this quartic could violate the existence statement. The local root calculation, small-divisor asymptotic, and boundedness do not prove or disprove such oscillation; contributions from divisors beyond the input scale remain uncontrolled to the precision needed for an ordinary limit. No stronger constant is assumed.

## Algebraic and formalization checks

For nonconstant `f` irreducible in `Z[X]`, Gauss's lemma makes it irreducible in `Q[X]`. Applying the automorphism `X -> aX+b` (`a!=0`) shows that every fixed rational affine restriction remains irreducible over `Q`. If two fixed rational polynomials agree in product with such a restriction on infinitely many integer inputs, the polynomial identity theorem forces one factor to be constant. This excludes factorizations by two nonconstant fixed integer-valued polynomials on any fixed arithmetic progression; it does not exclude input-dependent or non-polynomial factorizations.

A potentially misleading distinction is that affine restriction need **not** preserve irreducibility over `Z[X]`: `f(X)=X+1` is irreducible, but `f(2X+1)=2(X+1)`. The added factor is constant and does not give the reducible-quadratic divergence mechanism. The Lean file verifies both the general rational statement and this integer-content example.

Independently, `Erdos975CounterexampleSearch.eventual_positive_iff_leading_positive` proves that, under nonzero natural degree, the specification's integer eventual-positivity condition is exactly a positive leading coefficient. Existing independently checked results in `Erdos975Diagnostic.lean` identify the summands as ordinary divisor counts of truncated evaluations, prove that truncation versus absolute value changes only finitely many terms under positivity, and prove equivalence of real-index and natural-index limits. Including `n=0`, the floor at integer values, and zero denominators at isolated finite `x` therefore do not provide a counterexample. No formalization mismatch contradicting the intended conjecture was found.

All declarations in `Erdos975CounterexampleSearch.lean` were checked using `lake env lean` / `lake build`; `#print axioms` lists only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` and no use of the original admitted theorem. The file contains no disproof of the original conjecture.
