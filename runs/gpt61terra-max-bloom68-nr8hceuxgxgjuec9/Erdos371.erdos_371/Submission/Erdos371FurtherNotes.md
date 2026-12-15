# Erdős 371: fixed-period predictors and exact mismatch bounds

**Status.** None of the results here proves or disproves the ordinary-density
statement. The Lean theorems described below are checked. The asymptotic
prime-number deduction in Sections 2–4 is a paper argument from standard
Mertens estimates and a published theorem on smooth numbers in fixed
arithmetic progressions; it is **not formalized in Lean**. No import of
`Submission/Spec.lean` is used.

Write `P(0)=0`, `P(1)=1`, and otherwise let `P(n)` be the largest prime
factor of `n`. For `X>=2`, `1<=n<X`, put

```
d_X(n) = (log P(n+1) - log P(n)) / log X.
```

For `1<=n<X`, `|d_X(n)|<=1`, and `d_X(n)` is positive exactly when the
actual comparison is a rise. Set `d_X(0)=0`; this initial index is
exceptional because the actual comparison there is a rise. The equality
of the largest factors of consecutive integers is impossible.

## 1. A checked finite inequality

`Submission/Mismatch371.lean` proves the following for the cutoff proxy
sign `sigma_B(n)`, and in fact proves the pointwise identity for any sign
`s` in `{-1,1}`:

```
(|d| - s*d)/2 = |d| * 1_{s differs from sign(d)}.
```

For `d=0` both sides are zero. Summing it and bounding each `|d_X(n)|` by 1
gives, for every `B` and every `X>=2`,

```
1/2 sum_{n<X} (|d_X(n)| - sigma_B(n)*d_X(n)) <= M_B(X),   (1)
```

where `M_B(X)` counts disagreements between `sigma_B(n)` and the actual
comparison sign for `n<X`. The checked definition sets the `n=0` log gap
to zero; the real comparison at zero can still contribute to `M_B(X)`.
The general form with an arbitrary ±1 predictor follows from the same
pointwise identity. The file also checks the conditional asymptotic rule:
if the mean absolute gap is eventually at least `c` and the mean of
`sigma_B(n)*d_X(n)` tends to zero, then for every `epsilon>0` the mismatch
proportion is eventually at least `(c-epsilon)/2`. These analytic premises
are hypotheses in Lean, not unproved assertions hidden as axioms.

## 2. Uniform logarithmic-factor means in fixed residue classes

The following standard fixed-modulus smooth-number distribution is stated
in the equation labelled `eqq90` in the proof of the applications in the
arXiv source of Teräväinen, *On binary correlations of multiplicative
functions*, Forum Math. Sigma 6 (2018), e10, arXiv:1710.01195. For each
fixed positive modulus `Q`, every residue `r mod Q`, and every fixed
`0<t<1`,

```
#{1<=n<X: n == r (mod Q), P(n)<=X^t}/X -> rho(1/t)/Q.     (2)
```

Here `rho` is Dickman's function. The cited equation counts dyadic shells
`y<=n<=2y` with threshold `y^t`. To obtain (2), split `[1,X)` into finitely
many dyadic shells and discard the smaller tail. On each shell sandwich the
threshold `X^t` between `y^(t-eta)` and `y^(t+eta)`, apply the cited fixed
exponent formula, use continuity of `rho`, and then let the number of
shells tend to infinity and `eta` tend to zero. The displayed equality
applies also to non-coprime residue classes, as in the cited formula.

Since each `log P(n)/log X` is in `[0,1]`, integrating its distribution
function and using bounded convergence shows that the limit of

```
X^(-1) sum_{1<=n<X, n == r (mod Q)} log P(n)/log X
```

is the same for every `r` (namely `Q^(-1) integral_0^1 (1-rho(1/t)) dt`).
Replacing `n` by `n+1` changes the residue and only an endpoint, so for
*every fixed* `Q`-periodic real sequence `sigma` bounded by 1,

```
X^(-1) sum_{1<=n<X} sigma(n)*d_X(n) -> 0.                  (3)
```

This is a one-variable equidistribution fact. It does not assert the
ordinary two-variable independence of `P(n)` and `P(n+1)`.

## 3. An elementary positive mean-gap bound

For the predictor application one only needs *some* positive lower bound
on the mean of `|d_X(n)|`. This can be obtained from Mertens' reciprocal
prime theorem, a union bound, and the Chinese remainder theorem; it does
not require a two-prime sieve or an all-scales near-diagonal theorem.
We give one explicit choice of constants.

Let

```
a=3/8, b=47/100, delta=1/20,
M=log(94/75), K=log(125/94), L=log(17/13),
c0=M*(1-M/2-K-L) = 0.07537736... > 0.
```

Note `delta<a<b`, `2*b+delta=0.99<1`, `b/a=94/75`,
`(1-a)/b=125/94` and `(a+delta)/(a-delta)=17/13`. Define the prime interval
`I_X=(X^a,X^b]`, and let `M_X=sum_{p in I_X} 1/p`, with prime sums in this
section always over primes. Mertens gives

```
M_X -> M,    K_X := sum_{X^b<q<=X^(1-a)} 1/q -> K.
```

By the first two terms of inclusion–exclusion, the number of `1<=n<X`
divisible by a prime in `I_X` is at least

```
X*(M_X - M_X^2/2) - O(X^b+1).
```

If such an `n` has `P(n)>X^b`, then some prime `p in I_X` and some prime
`q` with `X^b<q<=X^(1-a)` divide `n`. The number of these exceptional `n`
is at most `X*M_X*K_X`. Hence

```
#{1<=n<X: X^a<P(n)<=X^b}/X >= M*(1-M/2-K) - o(1).       (4)
```

Now count those `n` in (4) whose `|d_X(n)|<=delta`. They have two distinct
primes `p=P(n) in I_X` and `q=P(n+1)` with
`p*X^(-delta)<=q<=p*X^delta`. For each distinct `p,q`, CRT gives at most
`X/(p*q)+1` possible `n<X`. Mertens, uniformly for `p in I_X`, gives

```
sum_{p*X^(-delta)<=q<=p*X^delta} 1/q
  <= log((a+delta)/(a-delta)) + o(1) = L + o(1).
```

The uniformity follows because the lower endpoint is at least
`X^(a-delta)` and the Mertens error tends to zero there. There are at most
`O(X^(2b+delta))=o(X)` ordered prime pairs in the displayed ranges. Thus

```
#{n in (4): |d_X(n)|<=delta}/X <= M*L + o(1).
```

Combining this with (4), at least `(c0-o(1))*X` actual adjacent pairs have
`|d_X(n)|>delta`. Consequently

```
liminf_X X^(-1) sum_{1<=n<X} |d_X(n)| >= delta*c0.          (5)
```

The decimal inequalities can be checked without a numerical logarithm
oracle: for `x>=0`,
`x-x^2/2 <= log(1+x) <= x-x^2/2+x^3/3`. Applying these to `19/75`,
`31/94`, and `4/13` gives the rational lower bound

```
c0 >= 473146415352771269 / 6495479160117187500 > 0.07284.
```

The rational calculation is checked by
`Erdos371GapCounts.rational_gap_constant_check`. Independently,
`Erdos371GapCounts.explicit_gap_constant_gt` checks the actual logarithmic
constant inequality `c0/40 > 9/5000`, using rational eighth-power bounds
for the logarithms. Neither lemma proves the Mertens or progression
estimates needed to apply this constant to prime factors.

There is also an immediate consequence that needs no smooth-number
arithmetic-progression input. Let `A(X)` and `B(X)` be the numbers of
actual rises and falls for `n<X`. Since the signed log gaps telescope,

```
0 <= sum_{n<X} d_X(n) = log P(X)/log X <= 1,
sum_{n<X} |d_X(n)| <= 2*A(X),
sum_{n<X} |d_X(n)| <= 2*B(X)+1.                            (5a)
```

`Submission/GapCounts371.lean` checks these finite inequalities and the
conditional implication from a positive mean-gap lower bound to positive
lower proportions in both directions. Combining (5a) with the paper
estimate (5) gives, for **each** direction, lower asymptotic density at
least `delta*c0/2 > 9/5000`. This lower bound is weaker than published
bounds, but its derivation uses only Mertens and CRT, not fixed-progression
smooth-number distribution. Estimate (5) itself is not formalized.

## 4. Consequence: fixed periodic predictors must miss

Let any **fixed** `Q`-periodic predictor `sigma(n)` take values in
`{-1,+1}`, and let `M_sigma(X)` count the actual comparison signs it gets
wrong for `1<=n<X`. The pointwise identity in Section 1, (3) and (5) imply

```
liminf_X M_sigma(X)/X >= (delta*c0)/2
    = log(94/75)*(1-log(94/75)/2-log(125/94)-log(17/13))/40
    = 0.00188443... > 9/5000.                              (6)
```

In particular this applies to each fixed cutoff `B>=2`: the corresponding
proxy sign is periodic modulo `primorial B`. The bound (6) is independent
of the chosen fixed period, but the scale from which it applies can depend
on that period. **It does not apply to a cutoff or period growing with
`X`.**

Thus a proof via `|actual bias| <= primorial B + 2*M_B(X)` cannot make its
normalized right-hand side vanish by fixing `B` and then taking `X` to
infinity. This is stronger than merely observing that the two factor
*values* disagree on a density-one set: it is a lower bound on actual
comparison-*sign* errors. It is not a disproof of density `1/2`: wrong
predictions in opposite directions can cancel in the signed bias, even if
there are linearly many mistakes. A moving cutoff and signed error
cancellation remain possible proof strategies.

`Submission/SignedMismatch371.lean` checks the precise distinction. Write
`C_B(X)` for actual rises missed by the predictor and `D_B(X)` for its
false rises. It proves the exact finite identities

```
actualRiseCount(X)-proxyRiseCount(B,X) = C_B(X)-D_B(X),
M_B(X) = C_B(X)+D_B(X),
```

and, for each fixed `B>=2`, the actual target is equivalent to
`(C_B(X)-D_B(X))/X -> 0`. It does **not** prove that limit. The file also
checks the conditional implication that, if the target holds and the
mismatch proportion has an eventual positive lower bound, both directional
error proportions have approximately half that bound. Combining this
checked implication with the nonformal estimate (6), one obtains
*conditionally on the target* that both error sets have lower density at
least `delta*c0/4 = 0.000942... > 9/10000`.

### A per-residue strengthening (also nonformal)

The same method actually yields a positive lower density for **each**
direction within every fixed residue class: for each fixed `Q>=1` and
`r mod Q`,

```
liminf_X #{1<=n<X: n == r (mod Q), P(n)<P(n+1)}/X
    >= delta*c0/(2*Q) > 9/(5000*Q),
```

and the same inequality holds with `<` reversed. Here the strict last
inequality follows from the rational check above. This is not an assertion
that either density exists, and the convergence scale can depend on `Q`.

For the proof, repeat Section 3 while imposing `n == r (mod Q)`. Once `X`
is large, all primes in the considered intervals exceed `Q`, so CRT gives
`X/(Qp)+O(1)` for `p|n` and at most `X/(Qpq)+1` when both `p,q|n` or
`p|n,q|n+1`. The number of pairs from `I_X` is at most `X^(2b)=o(X)`;
for the larger-factor exclusions, restrict `pq<X` and use Chebyshev's
prime-counting upper bound to obtain

```
#{p in I_X, q>X^b prime: pq<X}
    <= sum_{p in I_X} pi(X/p)
    << (X/log X) * sum_{p in I_X} 1/p = o(X).
```

For the near-diagonal exclusions, the number of pairs is still
`O(X^(2b+delta))=o(X)`. Thus at least `(c0/Q-o(1))*X` indices in each
fixed class have `|d_X(n)|>delta`. Equation (2) makes the mean signed gap
on that class `o(1)` after division by `X`; hence its positive and negative
weighted gaps are each at least `(delta*c0/(2Q)-o(1))*X`. Since
`|d_X(n)|<=1`, the stated lower bounds for counts follow. Every fixed
periodic predictor makes errors in every residue class, and summing these
bounds also recovers (6).

## 5. Other checked artifacts and the open analytic input

* `LogDensity371.lean` independently proves natural density implies
  logarithmic density. Hence, **assuming** Teräväinen's independently
  published logarithmic one-half result, any existing ordinary density of
  the exact rise set must be one half. That analytic hypothesis is not
  formalized.
* `FiniteBias371.lean` kernel-checks 7 rises and 3 falls below 10, but 1947
  rises and 1948 falls below 3895. It also checks actual label-graph cycles
  `2->3->5->2` (indices 2, 9, 15) and `2->5->3->2` (indices 4, 5, 3).
  Thus even actual prime-factor labels allow both orientations of a cycle;
  these are not single consecutive runs and say nothing about asymptotic
  frequencies. The bias examples disprove universal one-sided finite-bias
  inequalities, not a limiting density.
* `Truncated371.lean` checks zero proxy bias over a primorial period,
  density one half for each fixed proxy, and the finite mismatch transfer
  inequality.
* `LabelObstruction371.lean` proves that if a pair has labels `p,q`, any
  reversed-label pair at index `m` forces `p*q | n+m+1`. In particular,
  when `p,q>sqrt(2X+1)`, there is no reverse-label copy below `X`.
  Mertens plus the finite overlap inequality in that file yields at least
  `(2*log 2-1-o(1))*X` such pairs; this asymptotic count is not formalized.
  Their biases may cancel against pairs with *different* labels.

The exact missing step remains ordinary, all-scales cancellation of the
signed comparison bias, or an equivalent antisymmetric two-point
smooth-number correlation. The 2018 paper proves logarithmic density one
half; Tao and Teräväinen, *The structure of correlations of multiplicative
functions at almost all scales*, Algebra & Number Theory 13 (2019),
arXiv:1809.02518, prove ordinary density one half outside a
logarithmic-density-zero set of scales. The latter does not supply an
all-scales limit. The local literature corpus ends in 2022 and network
access was unavailable, so no claim is made about current literature
status.
