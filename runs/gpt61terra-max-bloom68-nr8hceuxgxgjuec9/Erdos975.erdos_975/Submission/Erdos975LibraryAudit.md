# Erdős 975: library/source audit and a concrete remaining target

## Outcome and scope

The exact statement in `Submission/Spec.lean` asks, for **every** irreducible,
nonconstant `f : ℤ[X]` that is eventually positive, for a positive `c` such
that

\[
 \frac{\sum_{0\le n\le\lfloor x\rfloor}\tau(\max(f(n),0))}
      {x\log x}\longrightarrow c.
\]

It specifies **existence** of the constant, not its predicted value. The
conclusion is a one-variable divisor-sum limit, for all degrees. The natural
floor in the file makes negative values contribute zero; eventual positivity
makes the exceptional terms finite. `Erdos975Diagnostic.lean` checks the
interpretation of the sum, the equivalence of natural and real cutoffs, and
admissibility of `X^d-X-1` for every `d ≥ 2`.

No declaration found in Mathlib, `/opt/tauceti`, or `/opt/lean-pool` proves
this limit or supplies an evident general theorem that does so. This is the
result of an extensive source search, not a claim of logical exhaustiveness
or a claim that no other proof exists. No proof or disproof of the full
specification is provided. In particular, the `sorry` declarations already in
`Spec.lean` are not used by the new bridge results.

The investigation did uncover a substantial and reusable chain from ideal
counting to a **conditional** polynomial-congruence-root mean. Its precise
hypotheses and the separate large-divisor obstruction are below. The kernel
also checks the actual `f=X` divisor-sum limit with constant `1` in the
existing `Submission/Erdos975Linear.lean`; this is only one linear case.

## What the formalized sources actually provide

* Mathlib's `NumberField.Ideal.tendsto_norm_le_div_atTop₀` counts nonzero
  integral ideals of `𝓞 K` of bounded **norm** in an arbitrary number field.
  Its linear main-term coefficient is positive by
  `NumberField.dedekindZeta_residue_pos`. It does not count divisors of
  `f(n)`.
* `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` and
  `NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply'`
  give Kummer–Dedekind for a minimal polynomial and a prime not dividing
  `RingOfIntegers.exponent θ`. They identify residue degrees with factor
  degrees. This is a prime-level statement and needs more work for prime
  powers and nonmonic input polynomials.
* Mathlib's `ArithmeticFunction.sum_Ioc_sigma0_eq_sum_div` is the ordinary
  divisor-summatory identity; its argument is `n`, not an arbitrary nonlinear
  `f(n)`. It supports the checked `X` case only.
* Mathlib's
  `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div` is **Abelian**: its
  hypothesis is the coefficient-sum asymptotic, and its conclusion is
  boundary behavior of an L-series. It is not the converse Tauberian theorem
  needed to obtain a sum.
* `/opt/tauceti/TauCeti/NumberTheory/LSeries/Landau.lean` proves
  `TauCeti.LSeries.landau`, a singularity theorem at the actual abscissa for
  nonnegative Dirichlet coefficients, not a summatory asymptotic.
  `/opt/tauceti/TauCeti/NumberTheory/ArithmeticDirichletSeries/Perron.lean`
  proves the truncated Perron **kernel**, while its introduction says the
  arithmetic summatory form is not proved there. `PrimePsi.lean` explicitly
  says its Wiener–Ikehara boundary package still waits on another theorem.
  None provides the required nonlinear polynomial sequence as input.
* The ported TauCeti declarations
  `TauCeti.IdealArithmeticFunction.normCoeff_eq_eulerProduct`,
  `TauCeti.IdealArithmeticFunction.isMultiplicative_eulerProduct`, and
  `TauCeti.IdealArithmeticFunction.normCoeff_moebius_mul_normCoeff_one`
  are valid **formal coefficient/convolution** statements about ideals. Their
  use below is not an assertion that an evaluated analytic Euler product or a
  polynomial-value asymptotic is already available.
* `/opt/lean-pool/LeanPool/SingularModuli/QuadraticOrder/RootCounting.lean`
  proves `QuadraticOrder.cardSqrts_prime_pow_coprime`: for odd prime `p`,
  `k>0`, and `p∤c`, it counts square roots of `c` modulo `p^k` via the
  Legendre symbol. This is a prime-power quadratic Hensel-lifting result,
  not an arbitrary-polynomial Hensel theorem or a divisor-sum asymptotic.

## Compatible ports and kernel-checked reductions

The project uses Lean `v4.33.1`; TauCeti uses `v4.34.0-rc2` and Lean Pool uses
`v4.34.0-rc1`. Nine relevant TauCeti source files were copied, preserving
copyright notices, under `Submission/TauCetiPort/`; imports were adapted to
this project, two explicit implicit binders were added in `Weight.lean`,
and a newer if-then-else lemma was replaced by `if_neg` in `Trivial.lean`.
The Lean Pool root-counting file was copied to
`Submission/LeanPoolPort/QuadraticRootCounting.lean`, replacing newer
`ite_eq_left/right` lemmas by `if_pos/if_neg`. These are source ports, not
assumed external theorems.

The following new files do not import `Submission.Spec`:

* `Submission/Erdos975SourceAudit.lean` defines `polynomialRootCoeff f` as
  \(\rho_f(q)=\#\{r\bmod q:f(r)=0\}\) for `q>0`, proves its Chinese-remainder
  multiplicativity, and defines `idealCoeff K` and its Dirichlet inverse.
  Writing \(a_K=\texttt{idealCoeff K}\) and
  \(h=\rho_f*a_K^{-1}\), the convolution factorization
  \(\rho_f=h*a_K\) is checked. A Tannery/dominated-convergence transfer
  gives
  \[
    \sum_{n\le N}\rho_f(n)/N\longrightarrow
       \left(\sum_{n\ge1}h(n)/n\right)\operatorname{Res}_{s=1}\zeta_K(s)
  \]
  **provided** \(\sum |h(n)|/n<\infty\). The residue is already positive.
  The file constructs equivalences between roots of `minpoly ℤ θ` mod a
  good prime, degree-one primes above it, and ideals of norm `p`, yielding
  `polynomialRootCorrection_good_prime`: \(h(p)=0\) when
  `p ∤ RingOfIntegers.exponent θ`. Finite bad-prime support requires the
  explicitly stated extra hypothesis `exponent θ ≠ 0`. An affine bridge
  covers another polynomial **only if** its displayed root relation is
  supplied.
* `Submission/Erdos975EulerBridge.lean` links those real ideal coefficients
  to the ported complex ideal Euler product and Möbius function, proves
  multiplicativity of `idealCoeff`, its inverse, and the root correction,
  and establishes strict positivity of the correction's total mass from
  absolute summability plus positive local factors. It tests the complete
  conditional root-mean result with `K=ℚ` and `f=X`, discharging all its
  hypotheses.
* `Submission/Erdos975LocalConvergence.lean` proves the exact criterion,
  for a real-valued multiplicative arithmetic function `F`,
  \[
    \sum_{n\ge1}|F(n)|<\infty
    \quad\Longleftrightarrow\quad
    \sum_{p\ \mathrm{prime}}\sum_{k\ge1}|F(p^k)|<\infty.
  \]
  The reverse direction bounds smooth-number Euler products uniformly.
  `positive_root_mean_of_prime_power_corrections` applies this with
  `F(n)=h(n)/n`: it proves a positive root mean if the prime-power tail is
  summable and each local sum
  \(\sum_{k\ge0}h(p^k)/p^k\) is positive. Both assumptions are explicit and
  are **not** discharged for a general irreducible `f`. The theorem is again
  tested with all assumptions supplied for `f=X`.
* `Submission/Erdos975QuadraticRootBridge.lean` tests the ported Lean Pool
  theorem on the genuinely quadratic polynomial `X²+1`. It proves for every
  odd prime `p` and `k≥1` that
  \(\rho_{X^2+1}(p^k)=2\) if \(({-1}/p)=1\), and `0` otherwise; it also
  proves \(\rho(2)=1\) and \(\rho(2^k)=0\) for `k≥2`. These are checked
  prime-power counts, not the quadratic divisor-sum limit.
* `Submission/Erdos975FixedPrime.lean` checks that `X²+X+2` has degree 2,
  is irreducible over `ℤ`, is positive at every integer, and takes only even
  values. It therefore satisfies the specification's polynomial hypotheses
  while violating the no-fixed-prime-divisor hypothesis of the quoted bound.
  This does not rule out a separate argument handling fixed primes.

### Concrete remaining arithmetic inputs for the root mean

There is a plausible route to discharge the above conditional root theorem,
though it is not completed in Lean. For a monic irreducible minimal
polynomial of degree `d`, at an unramified prime `p` outside the conductor,
let `r=ρ(p)` and let the prime ideals above `p` have residue degrees
`f₁,…,f_g`. Simple-root Hensel lifting would give `ρ(p^k)=r` for all
`k≥1`. The local correction power series would then be

\[
 H_p(t)=\left(1+\frac{rt}{1-t}\right)\prod_i(1-t^{f_i})
       =\left(1+(r-1)t\right)\frac{\prod_i(1-t^{f_i})}{1-t}.
\]

It is a degree-at-most-`d` polynomial, with constant coefficient `1`, zero
linear coefficient, and coefficients bounded in terms of `d`. Evaluating
its tail at `t=1/p` gives \(O_d(p^{-2})\). The finitely many bad primes need
separate prime-power root bounds, convergence, and positivity; the local
factor is expected to equal
\((1+\sum_{k≥1}\rho(p^k)p^{-k})\prod_i(1-p^{-f_i})>0\).
The checked prime-level equality by itself does **not** prove these
prime-power assertions. Note also that excluding conductor primes alone is
not the additional separability/unramified hypothesis required for simple
Hensel lifting.

For a general primitive nonmonic irreducible
\(f(X)=aX^d+\sum_{i<d}b_iX^i\), with `a≠0`, the mathematical candidate is
\(g(Y)=a^{d-1}f(Y/a)\), a monic integral irreducible polynomial. If
`α` is a root of `f`, `θ=aα` is integral and generates the same number
field. For `p∤a`, the bijection `y=ax` identifies roots of `f` and `g`,
since `g(aX)=a^{d-1}f(X)`. The affine bridge already checks this last
root comparison once its hypotheses are given; it does not construct
`K,θ,g` or establish all the exceptional-prime estimates for arbitrary `f`.
Even a completed root mean would not by itself prove the specification.

## Strongest relevant mathematical sources in `/corpus`

The following are mathematical TeX sources, **not Lean declarations**.

* `/corpus/src/1806.01404/1806.01404.tex`, introduction, reports the exact
  one-variable asymptotic for **all irreducible quadratics**, attributing
  published work to Scourfield, Hooley, and McKee. It also reports Erdős's
  arbitrary-degree \(\asymp x\log x\) bounds; those bounds alone do not
  imply convergence. Its statement that degree `>2` asymptotics were unknown
  is a statement of that paper's status, not an independently verified
  up-to-date global status claim.
* `/corpus/src/1704.02498/1704.02498.tex`, Theorem 1, explicitly proves
  \[
   \sum_{n\le N}\tau(n^2+2bn+c)
      =\frac{2L(1,\chi)}{\zeta(2)}N\log N+O(N)
  \]
  when \(\delta=b^2-c\) is nonzero squarefree and
  \(\delta\not\equiv1\pmod4\), with \(\chi=(4\delta/\cdot)\). In particular,
  \(\sum_{n\le N}\tau(n^2+1)=(3/\pi)N\log N+O(N)\). This is an actual
  one-variable positive example but is restricted to a quadratic subclass.
* `/corpus/src/1910.02832/1910.02832.tex`, Lemma 2.2, quotes Lü's
  arbitrary-degree root-count theorem: for an irreducible polynomial of
  degree `d≥2`,
  \[
    \sum_{q\le y}\rho_f(q)
      = C_fy+O_\varepsilon(y^{1-3/(d+6)+\varepsilon}).
  \]
  The main theorem in that paper counts **inputs having at least one**
  divisor in an interval and assumes `y≤x^(1−δ)`; it is not a multiplicity
  count for moduli beyond `x`, and is not the target divisor asymptotic.
* `/corpus/src/1102.1643/1102.1643.tex` develops Nair–Tenenbaum/Henriot
  **bounds** for multiplicative functions on polynomial values; the quoted
  theorem has a no-fixed-prime-divisor assumption and gives an upper bound,
  not a limiting constant. The checked example `X²+X+2` has fixed prime
  divisor `2`, so that hypothesis cannot be silently inferred from the
  specification.
* `/corpus/src/1802.00780/1802.00780.tex`, introduction, explicitly
  contrasts the one-variable problem with binary forms and says that an
  asymptotic for \(\sum_{n\le X}\tau(n^3+2)\) would be a major breakthrough.
  This describes the literature at the date of that source, not a proof of
  the current worldwide status of the existence-only variant.
* `/corpus/src/1006.3476/3linear.tex` quotes Greaves/Daniel asymptotics for
  irreducible **binary** cubic/quartic forms: two varying inputs. A fixed
  one-dimensional slice such as `y=1` is not implied by the two-dimensional
  average. `/corpus/src/1609.06588/1609.06588.tex` proves an arbitrary-degree
  result for `τ_k` on special incomplete norm forms in **`k−1` variables**,
  with `K/ℚ` Galois and a scaled nondegenerate region. For `k=3`, this uses
  two variables and `τ₃`; it does not specialize to the one-variable `τ₂`
  assertion by fixing a coordinate.
* The divisor-like-function/nilsequence sources
  `/corpus/src/1011.0019/1011.0019.tex` and
  `/corpus/src/1405.1018/1405.1018.tex` involve affine-linear divisor
  arguments, not unrestricted nonlinear polynomial arguments. The
  Tauberian result in `/corpus/src/1903.01566/1903.01566.tex` addresses
  additive divisor correlations and requires substantial boundary input;
  it does not deliver polynomial-value coefficients.

## Why the ideal/root route does not yet finish the theorem

The following reductions are mathematical consequences of the root mean and
standard divisor bounds, **not Lean proofs of their analytic estimates**;
finite pairing identities are checked in `Erdos975Pairing.lean`,
`Erdos975Cubic.lean`, and `Erdos975Hyperbola.lean`.

Let `d≥3`, let `f` satisfy the specification, and let `C_f>0` be the root
mean coefficient from Lü's result. For large integer `X`, put

\[
 R_f(X)=\sum_{X<q\le\sqrt{f(X)}}
    \#\{1\le n\le X:\; f(n)>0,\ q\mid f(n),\ q^2\le f(n)\}.
\]

The divisor hyperbola identity, the root mean, and the elementary divisor
bound give
\[
 S_f(X)=2C_f X\log X+2R_f(X)+O_f(X),
 \qquad S_f(X)=\sum_{1\le n\le X,\ f(n)>0}\tau(f(n)).
\]
Thus the requested limit exists for this `f` **if and only if**
`R_f(X)/(X log X)` has a finite limit. The latter limit need not be the
predicted `(d−2)C_f/2`; it is nonnegative, so any finite value gives the
required strictly positive constant. This is an existence-only reduction,
not an assumption of the conventional predicted constant.

For the formally admissible cubic `f(n)=n³−n−1`, the remaining pairs satisfy
\[
  X<q\le\lfloor\sqrt{X^3-X-1}\rfloor\asymp X^{3/2},\quad
  1\le n\le X,\quad q\mid n^3-n-1,\quad q^2\le n^3-n-1.
\]
There is also an equivalent fixed-band formulation (up to `O_f(X)`):
\[
 S_f(X)=2C_f X\log X+
   \sum_{X<q\le X^2-2}\#\{1\le n\le X:q\mid n^3-n-1\}+O(X).
\]
Replacing `X²−2` by `X²` changes the count by at most `2X`.
The corresponding exact finite fixed-band and hyperbola identities are
kernel-checked; the root-mean/error estimates are not.

A reason the missing range is not closed by the root mean alone is that its
expected per-modulus count is very small. Fix `1<u<v<d/2`, and let
`N_q` be the number of the above hyperbola pairs for
`X^u<q≤X^v`; let `λ_q` be its standard root-density main term. Uniform
prime-power root bounds imply `λ_q<1/2` for large `X`. Since `N_q` is an
integer, `|N_q−λ_q|≥λ_q`; Lü's root mean gives
\(\sum_{X^u<q≤X^v}\lambda_q\sim C_f(v-u)X\log X\). Therefore summing
**absolute** per-modulus errors cannot produce `o(X log X)`. The unresolved
input is signed aggregate cancellation or an equivalent structural theorem.

A specific possible route is to estimate normalized roots in the shrinking,
modulus-dependent intervals needed by `R_f`. Hooley's fixed-frequency
root equidistribution (quoted in `/corpus/src/2003.13100/2003.13100.tex`)
and the moving-target Erdős–Turán inequality
(`/corpus/src/0903.1834/0903.1834.tex`) handle moduli up to a fixed
multiple of `X`, as detailed in `Erdos975MovingRoot.md`. But for `q≫X`
the target interval has length approximately `X/q`, and fixed-frequency
`o(q)` bounds are too weak at the `X` scale. The explicit growing-frequency
criterion for dyadic blocks, including the cubic `q≤X^(3/2)` range, is in
`Erdos975SquareRoot.md`, equations (H7)–(H8); it is a sufficient target, not
an established estimate.

## Reproduction and boundaries

Build the new files with

```sh
lake build Submission.Erdos975SourceAudit Submission.Erdos975EulerBridge \
  Submission.Erdos975LocalConvergence Submission.Erdos975QuadraticRootBridge \
  Submission.Erdos975FixedPrime
```

Verification performed: the generated artifacts for all copied dependencies
and the five new bridge/witness modules were removed and the command above
rebuilt them successfully. `#print axioms` for the main results, ported
Euler-product/Möbius declarations, quadratic tests, and fixed-prime witness
reported only `propext`, `Classical.choice`, and `Quot.sound`. The actual
`X`-case theorem in `Submission/Erdos975Linear.lean` was separately checked
and has the same axiom set, although that file imports `Spec.lean` for the
sum definition. A scan of all 15 new/copied Lean files found no admission or
new axiom tokens outside comments and strings.

The analytic root-mean and middle-band statements in the Markdown notes are
explicitly distinguished from those Lean theorems. `Submission/Spec.lean`
was not modified; its SHA-256 remains
`da4dfe02e9dcc63b39f7148a83024b91410547b0051e3ee8b727e0d9d1f1ebb3`.
No new proof relies on either of its admitted declarations.
