# Erdős 478: definability, bounded curves, and first hits

## Status and main conclusions

For an odd prime let `q=p-1`, `f_n=n! mod p` for `0<=n<=q`, and

\[
 A_p=\{f_1,\dots,f_q\},\quad a_p=|A_p|,\quad D_p=q-a_p.
\]

The specification asks for `a_p/p -> 1-1/e` over **all** primes. It is
not proved or disproved here. `Submission/Spec.lean` was not edited. In
particular, the unconditional non-definability statements below concern
the **graph** and certain restricted descriptions of the support; they do
not establish non-definability of `A_p` by an arbitrary first-order formula.
No claim of literature-wide novelty is made; external DNS was unavailable.

The main findings, with dependencies and quantifiers explicit, are:

1. **CDM conditional disproof.** If one fixed ring formula `phi(y,c)` and a
   fixed number of arbitrary field parameters `c_p` define `A_p` for all
   sufficiently large primes, then `a_p/p` is eventually within
   `O_phi(p^(-1/2))` of a finite set of rational numbers. Hence it is
   eventually separated by a positive constant from `1-1/e`. This is an
   implication from an *unproved* premise, not a disproof of the Spec.
2. **Unconditional graph/orbit obstruction.** No such formula with uniformly
   bounded vertical fibres can even contain a factorial graph on consecutive
   index intervals of lengths tending to infinity. This remains true with
   arbitrary fixed-length parameter tuples, and it rules out a uniformly
   definable full *signed* skew-product orbit. Its proof combines an explicit
   finite polynomial-degree lemma with algebraic boundedness of pseudofinite
   fields; both ingredients and the use of ultraproducts are stated below.
3. **Support is a different question.** On a set of primes of density one,
   neither `A_p` nor its complement is bounded in size. Thus no Boolean
   combination of a bounded number of bounded-degree unary polynomial
   equations, even with arbitrary prime-dependent coefficients, can define
   `A_p` on a positive-density set of primes. Character sums also rule out
   bounded-exception Boolean combinations of fixed-order multiplicative
   cosets. An independent Chebotarev argument excludes finite unions of
   **fixed** nonlinear polynomial images, even after adding a bounded number
   of arbitrary prime-dependent exceptional points, on a set of primes of
   explicitly positive lower density. Arbitrary first-order definitions with
   additive structure remain unruled-out.
4. **First hits.** There is a proved Poisson law for targets that are cosets
   of index `m=p^o(1)` when the starting phase is uniform on one marked
   orbit. It is not the singleton target `m=q`, and it does not determine
   the distinguished factorial window. The exact singleton first-hit and
   phase-sensitive return criteria are displayed in Section 7.
5. Two independent finite consequences are machine-checked in Lean:
   `p-2 <= a_p(a_p-1)`, and least-residue parity reconstructs the natural
   order. See `Submission/DefinabilityFactorialRatios.lean` and
   `Submission/DefinabilityParity478.lean`.

## 1. What finite-field counting actually forces

Let `phi(y,c)` be a fixed formula of the **ring language**, with `y` one
field variable and `c` a fixed-length tuple of field parameters. The
Chatzidakis--van den Dries--Macintyre (CDM) counting theorem gives a
constant `C_phi` and a finite set of positive rationals `M_phi` such that,
for every finite field `F_p` and every parameter tuple, the set
`S=phi(F_p,c)` either has `|S|<=C_phi` or

\[
 \bigl||S|-\mu p\bigr|\le C_\phi\sqrt p
 \quad\text{for some }\mu\in M_\phi.                       \tag{1}
\]

Include 0 among the normalized candidate values for the bounded case.
The theorem is uniform in `c`; the parameters may depend arbitrarily on
`p`. It applies to every fixed first-order formula, not merely existential
formulas. See Kowalski, `/corpus/src/math_0504316/math0504316.tex`,
Corollary `cor-number`, for the rational measures and parameter uniformity.

Consequently, if `S=A_p` on an infinite set of primes, every cluster point
of `a_p/p` along that set is in the same *finite rational set*. In
particular, if `a_p/p` tends to any irrational number along an infinite
subsequence, no one formula with a bounded tuple of arbitrary parameters
can define the support on that subsequence. Conversely, if a formula defines
`A_p` for all large primes, put

\[
 \eta=\min_{\mu\in M_\phi\cup\{0\}}|\mu-(1-1/e)|>0.
\]

For all sufficiently large primes,
`|a_p/p-(1-1/e)|>=eta/2`. Here `1-1/e` is irrational because `e` is
irrational. **The definition of the support is the missing premise.** CDM
alone proves neither that such a definition exists nor that the target
limit holds. It also does not force the normalized cardinalities to have a
limit: for example, the set of fourth powers has limiting densities 1/4
and 1/2 along `p=1 mod 4` and `p=3 mod 4`, respectively.

A fixed finite-type algebraic family over `Z`, with finitely many bounded
field parameters and a uniformly defined morphism or rational map to
`A^1`, gives a ring formula for the image of its `F_p`-points; projective
charts are a finite disjunction. Thus (1) applies to the **image**. Merely
being described by a differential equation, an infinite-dimensional
function space, a varying-degree polynomial, or a map not uniformly
interpretable over `F_p` is not such a family. A finite collection of
bounded-length ring formulas is also covered, by taking the union of their
finite rational candidate sets.

A useful distinction: if instead `a_p` is asserted to be **the number of
rational points itself** of a uniformly bounded-complexity algebraic set
`X_p` (no projection or identification needed), uniform Lang--Weil and
boundedness of the components give integer leading coefficients. Because
`a_p<=p-1` and `a_p>=sqrt(p-1)` (Section 4), this stronger hypothesis
would force

\[
 a_p=p+O(\sqrt p).                                          \tag{2}
\]

Non-`F_p`-defined geometric components only contribute through their
lower-dimensional intersections; one repeats in lower dimension. The
constant in (2) depends on the family. This too is conditional and would
contradict the Spec. It is **not** valid for a projection/image: the image
of `x -> x^2` already has density 1/2.

There is an unconditional exclusion for a more restricted point-count
family. Suppose every `X_p` has geometric dimension at most 1, uniformly
bounded complexity, and every geometric curve component has genus-0
normalization. Then its point count is `k_p p+O(1)` for a nonnegative
integer `k_p`: a smooth projective genus-0 curve over a finite field has
`p+1` points, and singularities, deleted points, and intersections of
non-`F_p`-defined components contribute only `O(1)`. If this count equals
`a_p`, (7) forces `k_p=1` for all large primes in question, and hence
`D_p=O(1)`. By (8), equality is impossible on a positive-density set of
primes, even with arbitrary bounded family parameters. The genus and
dimension hypotheses and equality of **point counts**, rather than merely
a projection image, are essential.

If the support formula is **parameter-free** and works for every large
prime, Ax's description of first-order sentences over prime fields plus
Chebotarev gives an additional conclusion. CDM's finitely many leading
coefficient strata are sentence spectra; apart from finitely many primes
they are finite Galois/Frobenius conditions, hence have rational prime
natural densities. Therefore the prime average of `a_p/p` exists and is
rational, even if the pointwise limit oscillates. Moreover Section 4 shows
`D_p -> infinity` in prime density. The bounded-complement stratum is a
sentence spectrum of density zero, hence is finite by the Ax--Chebotarev
fact. CDM would then imply

\[
 \delta p\le a_p\le(1-\delta)p
\quad\text{for every sufficiently large prime}              \tag{3}
\]

for some `delta>0` depending on the putative formula. With arbitrary
varying parameters, only the corresponding upper bound in prime density
follows: the chosen parameters can select prime subsets non-definably, so
one cannot invoke Ax on their choices. In neither case is existence of the
formula proved.

## 2. Order and least-residue parity cannot be uniformly ring-definable

Suppose a fixed ring formula, even with arbitrary fixed-length parameters,
defined a strict total order on `F_p` for infinitely many primes. For an
element `t`, the initial segment `I_t={x:x<t}` is a uniformly definable
one-variable family. Its sizes realize each of `0,1,...,p-1`. But CDM
says all normalized initial-segment sizes are within `O(p^(-1/2))` of a
fixed finite rational set. Choosing a proportion outside that set is a
contradiction. Thus no such order exists, in particular not the natural
order on least representatives. This also shows why simply quantifying an
integer index in the field is not enough to impose `0<=n<p` with its
natural order.

For odd `p`, write `eps(x)=(-1)^r` for the least representative
`r in {0,...,p-1}`. An exact identity is

\[
 x<y\quad\Longleftrightarrow\quad
 \epsilon(x-y)\ne\epsilon(x)\epsilon(y),                    \tag{4}
\]

because subtraction wraps by the odd number `p` exactly when `x<y`.
Therefore even a uniform predicate for parity of the least representative
would define the forbidden order. The corresponding arithmetic fact is
proved in `DefinabilityParity478.lean`; no model-theoretic axiom is built
into that Lean file.

A stronger analytic obstruction follows from Kowalski's uniform
one-variable definable exponential-sum theorem: for fixed `phi(y,c)`,

\[
 \max_{h\ne0}\left|\sum_{y\in\phi(F_p,c)}e^{2\pi i h y/p}\right|
 \ll_\phi\sqrt p                                             \tag{5}
\]

uniformly in `p`, `h`, and `c`. Indeed its only exceptional case for the
phase `f(y)=y` is a bounded set, which is harmless. Fourier completion
then gives interval discrepancy `O_phi(sqrt(p) log p)`. In particular,
a uniformly definable cyclic interval must have its size or complement
bounded: CDM first rules out unbounded sublinear sizes, and (5) rules out
positive-proportion intervals. A proof that the actual supports have a
Fourier coefficient `omega(sqrt(p))` along infinitely many primes would
therefore refute bounded-complexity support definability, but such an
estimate is **not** established here and would not itself settle the Spec.

## 3. The factorial graph cannot have bounded algebraic or FO complexity

### 3a. A finite degree lemma

Let `I={a,...,a+N-1} subset {0,...,p-1}`. If a nonzero polynomial
`P(X,Y) in F_p[X,Y]` of total degree at most `d` satisfies
`P(n,n!)=0` for every `n in I`, then

\[
 N\le C(d):=\frac{d^3+3d^2+5d}{3}.                         \tag{6}
\]

The same statement holds for the signed values `(-1)^(n+1)n!`.
Coefficients of `P` may depend arbitrarily on `p`. In particular any curve
containing the full factorial graph has degree at least
`(3p)^(1/3)-2` for large `p`.

*Proof.* Remove the largest common power of `Y`: all factorials are
nonzero. Write

\[
 P(X,Y)=\sum_{k=0}^{s-1}a_k(X)Y^{i_k},\qquad
 0=i_0<i_1<\cdots<i_{s-1}=r\le d,
\]

with nonzero `a_k` and `deg(a_k)<=d-i_k`. For `j>=0` put
`g_j(X)=product_(h=1)^j(X+h)`, with `g_0=1`, and form the `s x s` matrix

\[
 M_{j,k}(X)=a_k(X+j)g_j(X)^{i_k},\qquad 0\le j,k<s.
\]

For each `n` such that `n,...,n+s-1` lie in `I`, all shifted equations
annihilate the nonzero vector `(f_n^{i_k})_k`, so `det M(n)=0`. On the
other hand, its determinant is a **nonzero** polynomial: in the determinant
expansion the degree of the term for a permutation `pi` is
`sum_k deg(a_k)+sum_j j*i_(pi(j))`. The strict rearrangement inequality
makes the identity permutation the unique highest-degree term, with
nonzero leading coefficient. Thus

\[
 \begin{aligned}
 \deg\det M
 &=\sum_k\deg a_k+\sum_{j=0}^{s-1}j i_j\\
 &\le\sum_{i=0}^{r}(d-i+i^2)
  =(r+1)d+(r^3-r)/3.
 \end{aligned}
\]

There are `N-s+1` distinct roots, unless `N<s`, in which case (6) is
immediate. Hence

\[
 N\le (r+1)d+(r^3-r)/3+s-1
   \le (r+1)d+(r^3+2r)/3\le C(d).
\]

For signed factorials the shift factor is `(-1)^j g_j(X)`; the same
unique-leading-term proof works. □

This is stronger than the observation that the univariate interpolating
polynomial has degree `p-1` or `p-2`. High interpolating degree *alone*
does not rule out a first-order graph: for example, `x` on squares and
`-x` on nonsquares is uniformly definable, has interpolating polynomial
`x^((p+1)/2)`, and its graph lies on the fixed curve `Y^2=X^2`.

### 3b. From finite fibres to a bounded curve

We use the following standard model-theoretic dependency. Infinite
pseudofinite fields are algebraically bounded: for any definable
`X subset K^m x K`, finitely many polynomials cover each finite vertical
fibre by a nonzero specialized polynomial. One source is Walsberg--Ye,
*Ez fields*, arXiv:2103.06919, Theorem E and the discussion that
pseudofinite fields are perfect bounded PAC fields and hence Ez.

It implies this uniform finite-field consequence:

> For every fixed ring formula `Phi(x,y,c)` and integer `B`, there is a
> degree bound `d(Phi,B)` such that, for every prime `p` and every tuple
> `c in F_p^m` for which every `y`-fibre has size at most `B`, the set
> `Phi(F_p^2,c)` is contained in the zero set of some **nonzero**
> `P_p(X,Y)` of total degree at most `d(Phi,B)`.

*Proof of the consequence.* If not, choose counterexamples with no curve
of degree at most `j`. Necessarily `p_j>j`, since `X^p-X` vanishes on all
`F_p^2`. A nonprincipal ultraproduct is a pseudofinite field `K`, and the
formula has fibres of size at most `B` by Los's theorem. Algebraic
boundedness supplies finitely many nonzero polynomials in `K[X,Y]` whose
product vanishes on the entire definable relation. This is a nonzero
polynomial of some fixed degree `d`; Los transfers its coefficients and
vanishing property to the counterexamples for ultrafilter-many `j>=d`, a
contradiction. □

Combining this consequence with (6) proves the following unconditional
statement:

> For any fixed `Phi` and `B`, and any choices of parameters `c_p`, if
> `Phi` has all vertical fibres of size at most `B`, it cannot contain
> `(n,n!)` for every `n` in consecutive intervals whose lengths tend to
> infinity. The same holds for signed factorials.

In particular the actual factorial function `F_p -> F_p` is not uniformly
ring-definable for infinitely many primes, even with parameters. Nor is its
signed graph, nor any uniformly bounded-fibre definable relation containing it.

For a quantifier-free relation with at most `s` atomic polynomials of
degree at most `D`, if `p>sD+B`, every graph point lies on the union of the
nonzero atomic curves: otherwise the identical truth vector occurs for at
least `p-sD>B` values in that vertical fibre. Their product has degree at
most `sD`, so (6) gives the explicit lower bound
`sD >= (3N)^(1/3)-2` for a run of length `N`. This is a degree/atom-count
bound, not a claimed effective bound on the length of an arbitrary
quantified formula.

Crucially, this result does **not** prove that `A_p` itself is
undefinable: a graph can be very complicated while its projection is a
simple definable set. The relation `y in A_p`, for example, has large
vertical fibres and is not covered by the bounded-fibre argument.

## 4. Actual support bounds and a qualitative prime-density theorem

Adjacent factorials give

\[
 A_p/A_p=\mathbb F_p^*,\qquad p-2\le a_p(a_p-1),             \tag{7}
\]

because `n=f_n/f_(n-1)` for `2<=n<=q` and `1=1/1`. In particular
`a_p>=sqrt(p-1)`. Both (7) and the exact connection with the natural
remainder image in the Spec are proved without `sorry` in
`DefinabilityFactorialRatios.lean`. These are sublinear lower bounds; the
stronger known all-prime estimate `(sqrt(2)+o(1))sqrt(p)` is due to
Grebennikov--Sagdeev--Semchankau--Vasilevskii, arXiv:2204.01153.

The following prime-density statement is also unconditional, but relies on
Chebotarev and is not a pointwise growing deficit:

\[
 \text{For every fixed }M,\quad
 \frac{\#\{p\le X:D_p\le M\}}{\pi(X)}\longrightarrow0.       \tag{8}
\]

A short proof, also recorded in `Submission/DensityOneDeficit.md`, is as
follows. Put
`F_d(X)=product_(j=1)^d(X+j)-1` and let `rho_d(p)` be its number of
roots. `F_d` is irreducible over `Q`: in a monic factorization `GH=F_d`,
`G(-j)H(-j)=-1` for `1<=j<=d`, so `G+H` has `d` roots although it has
smaller degree. Hence distinct-degree `F_d` are coprime. For any fixed
`H`, all sufficiently large primes avoid the finitely many pairwise
resultants and the integers `d!-1` for prime `d<=H`. At such a prime,
the roots for these `d` are disjoint, are nonzero, and each root is a
nonfinal occurrence in a factorial fibre. Therefore

\[
 D_p\ge\sum_{\ell\le H\atop\ell\text{ prime}}\rho_\ell(p)
       \ge T_H(p):=\sum_{\ell\le H\atop\ell\text{ prime}}
                      \rho_\ell(p)/\ell.                   \tag{9}
\]

Chebotarev and transitivity give `E rho_ell=1` in the prime average. For
**distinct primes** `ell,m`, the joint Galois action on their root sets is
transitive: every orbit size is divisible by coprime `ell,m` and at most
`ell*m`. Burnside then gives `E rho_ell rho_m=1`. Since
`rho_ell^2<=ell rho_ell`,

\[
 E T_H=\mu_H:=\sum_{\ell\le H\atop\ell\text{ prime}}1/\ell,\qquad
 \operatorname{Var}(T_H)\le\mu_H.
\]

Chebyshev bounds the upper prime density of `D_p<=M` by
`mu_H/(mu_H-M)^2`; send `H` to infinity using divergence of the prime
harmonic series. This proves (8). It does not say `D_p` grows for every
prime, nor give `D_p>>p`.

## 5. Unconditional exclusions for restricted support descriptions

First consider any Boolean combination of at most `s` polynomial equations
in `y` of degree at most `D`, with arbitrary coefficients depending on
`p`. Once identically zero polynomials are discarded, their combined root
set has size at most `sD`, and the truth value is constant outside it.
Thus the defined set or its complement has size at most `sD`. By (7)--(8),
for fixed `s,D` this cannot equal `A_p` on a positive-density set of
primes, regardless of how the coefficients and Boolean combination vary.
In particular there is no uniform quantifier-free support formula.

There is also a useful exclusion beyond quantifier-free formulas. Let
`H<=F_p^*` have index `m`. Garaev--Luca--Shparlinski, arXiv:math/0403422,
prove uniformly for every nonprincipal multiplicative character

\[
 \Bigl|\sum_{n=1}^{q}\chi(n!)\Bigr|
 \ll p^{7/8}(\log p)^{1/4}.                                \tag{10}
\]

Character orthogonality gives, for every coset `C` of `H`,

\[
 \#\{1\le n\le q:f_n\in C\}
 =q/m+O\bigl(p^{7/8}(\log p)^{1/4}\bigr).                  \tag{11}
\]

This counts **indices with multiplicity**, not distinct support values.
Nevertheless every factorial fibre has size `O(p^(2/3))` by an elementary
gap argument: for each gap `d`, a collision satisfies a degree-`d`
polynomial, hence there are at most `d` such starts; for consecutive gaps
of one fibre, at most `H(H+1)/2` have length at most `H` and the rest have
total span at most `p`, so choose `H` of order `p^(1/3)`. Consequently, if

\[
 m=o\bigl(p^{1/8}(\log p)^{-1/4}\bigr),
\quad |A_p\cap C|\gg p^{1/3}/m                               \tag{12}
\]

uniformly for all cosets, and every coset is hit. Since Wilson forces
`1!=(p-2)!` at distinct indices for `p>=5`, `A_p` is proper in
`F_p^*`. Therefore it is **not a union of `H`-cosets** for any such
subgroup and all sufficiently large `p` in the specified regime.

More generally, for a union `U` of `H`-cosets,

\[
 |A_p\triangle U|\ge
 \min\bigl(D_p,\,c p^{1/3}/m\bigr).                           \tag{13}
\]

For a proper `U`, an omitted coset supplies the second bound; for `U=F_p^*`
the difference is `D_p`. Thus (8) implies that no Boolean combination of
finitely many bounded-order multiplicative power-coset tests, plus a
bounded number of arbitrary exceptional points, can define `A_p` on a
positive-density set of primes. The common subgroup has bounded index.
This does **not** cover tests such as `y+1` being a square or general
quantified formulas.

Bounded quantifier rank or a bounded number of variable names alone is also
insufficient: the formula `product_(a in A_p)(y-a)=0` uses one variable and
has quantifier rank zero for each prime, but its degree and syntax grow with
`p`. Likewise the existential image `exists x, y=P_p(x)` using the
factorial interpolant has unbounded complexity. Counting the number of
possible fixed-length parameters alone is not a proof: one particular table
can be succinct. Section 3 does imply that formulas for the **graph** have
unbounded total length as `p` grows, in a fixed finite ring vocabulary, even
with arbitrary boundedly many parameters. This is non-effective and does not
eliminate a different succinct support formula.

### 5a. Fixed polynomial images, with arbitrary bounded exceptions

Here is an independent, unconditional obstruction to a substantial class
of existential descriptions. Fix polynomials `P_i in Q[X]` of degrees
`d_i>=2`, for `1<=i<=s`, and put

\[
 U_p=\bigcup_{i=1}^s P_i(\mathbb F_p),\qquad
 \Delta=\frac1{\prod_i d_i!},
\]

for primes of good reduction. For **every fixed** integer `B>=0`,

\[
 \underline\delta_{\rm prime}\{p:|A_p\setminus U_p|>B\}\ge\Delta.
                                                                \tag{13a}
\]

The lower density is relative to the rational primes. In particular,
`A_p` cannot be contained in or equal to `U_p` plus at most `B` arbitrary
additional points for all sufficiently large primes. The additional points
may depend on `p` in any way. This result concerns *fixed rational-coefficient*
polynomials; it does not cover polynomial coefficients that vary with `p`.
It does not prove a linear-sized difference or settle the Spec.

*Proof of (13a).* Choose an odd prime `ell>max d_i` which avoids the
finitely many prime divisors of denominators and leading coefficients.
Let `b_ell=1/ell!`. For `p>ell+1`, Wilson gives

\[
 b_\ell\bmod p=(p-1-\ell)!\bmod p\in A_p.                   \tag{13b}
\]

Write `P_i=A_i/M_i` with `A_i in Z[X]`, `ell` dividing neither `M_i` nor
the leading coefficient of `A_i`. The equation `P_i(x)=b_ell` is
`F_i(x)=ell! A_i(x)-M_i=0`. The reciprocal polynomial
`X^d_i F_i(1/X)` is Eisenstein at `ell`: its leading coefficient is an
`ell`-adic unit, all other coefficients are divisible by `ell`, and its
constant coefficient has valuation exactly one. Thus `F_i` is irreducible
over `Q_ell`, and any local root field is totally ramified of degree `d_i`.

Let `K` be the common splitting field over `Q`, fix a place above `ell`,
and let `I` be its inertia group. Total ramification implies that `I` acts
transitively on each root set: if `E` is a local root field and `L` is the
local common splitting field, then `E` intersects the unramified field
`L^I` only in `Q_ell`, so `I Gal(L/E)=Gal(L/Q_ell)`. Wild inertia is an
`ell`-group, but the common Galois group embeds in `prod_i S_(d_i)` and
`ell>max d_i`; therefore wild inertia is trivial. The remaining inertia is
cyclic. A **single generator** acts as a `d_i`-cycle on every root set, so
it fixes no root of any `F_i`. This common generator is essential: separate
derangements need not be compatible in correlated splitting fields.

Chebotarev now gives a set of prime natural density at least
`1/|Gal(K/Q)|>=Delta` on which none of the equations has a root modulo
`p`, and (13b) supplies a factorial value outside `U_p`. More precisely,
for this fixed `ell`, the full set of such root-free primes, apart from
finitely many bad primes, is a union of Frobenius classes and has a natural
density `delta_ell>=Delta`.

To allow arbitrary `B` exceptional points, choose any `N>B` distinct such
primes `ell_1,...,ell_N`. The corresponding rational numbers `b_j` have
distinct reductions and lie in `A_p` for all but finitely many `p`. Let
`M_p` count the `b_j` outside `U_p`. Chebotarev gives
`avg_p M_p=sum_j delta_(ell_j)>=N Delta`. If
`S_B={p:|A_p minus U_p|>B}`, then, outside finitely many primes,
`M_p<=B+(N-B)1_(S_B)(p)`. Hence

\[
 \underline\delta_{\rm prime}(S_B)
 \ge\frac{N\Delta-B}{N-B}.
\]

Letting the fixed integer `N` tend to infinity proves (13a). No independence
of the different splitting fields is needed. □

**Concrete example.** For `P_1(x)=x^2+1` and `P_2(x)=x^3+2`, the bound
can be sharpened to `1/6` for every fixed `B`. Indeed, for every odd prime
`ell>=5`, both `b_ell-1` and `b_ell-2` have `ell`-adic valuation `-1`.
The quadratic root field is therefore ramified at `ell`; the cubic
`x^3=b_ell-2` is irreducible with Galois group `S_3` and its unique
quadratic subfield is `Q(sqrt(-3))`, unramified at `ell`. The two splitting
fields are linearly disjoint, so simultaneous rootlessness has density
`(1/2)(1/3)=1/6`. The same averaging argument applies. For instance, with
`ell=5` and `p=13`, the value `1/120=7!=9 mod 13` belongs to neither image.

### 5b. Extension to certain rational maps

The same bound (13a) holds for fixed rational maps `R_i in Q(X)` of degrees
`d_i>=2`, provided **every geometric pole has order at least two**. Here
`U_p=(union_i R_i(P^1(F_p))) intersect F_p`; this even allows the point at
infinity in the input. The proof needs the pole hypothesis and does not
cover general rational functions or arbitrary algebraic images.

To see the extension, take `ell` larger than all degrees and outside the
finite bad-reduction and pole-discriminant sets; also avoid the finitely
many `ell` for which `b_ell` is a critical value or equals an `R_i(infinity)`.
For each chosen `ell`, discard the finitely many residue characteristics
where `b_ell` and a finite `R_i(infinity)` become equal. Every pole then
lies in the maximal unramified extension of `Q_ell`, with distinct poles
having distinct reductions. For any solution of
`R_i(x)=b_ell`, reduction forces `x` to approach a pole. At a finite pole
`alpha` of order `e`, the good-reduction unit factors give
`v_ell(x-alpha)=1/e`; at infinity they give `v_ell(x)=-1/e`. As `e>=2`, no
such root lies in an unramified extension. Thus **no root is fixed by all
inertia**. Wild inertia is again trivial because `ell>max d_i`; a generator
of the cyclic tame inertia fixes no root of any equation. Chebotarev and
the same many-witness averaging complete the proof. □

## 6. The definable transition is not the definable orbit

Define, on `(F_p^*)^2`, the piecewise ring-definable map

\[
 s(x)=\begin{cases}x+1&x\ne-1,\\1&x=-1,\end{cases}
 \qquad T(x,y)=(s(x),xy).                                    \tag{14}
\]

This is a fixed formula with no order predicate. Starting at `(1,1)`,

\[
 T^n(1,1)=(n+1,n!)\quad(0\le n\le q-1),\qquad T^q(x,y)=(x,-y).
\]

Every orbit has length `2q`. The entire orbit of `(1,1)` has exactly two
points above each first coordinate, namely the values `+/-n!`. Section 3
therefore proves that this orbit is **not** uniformly ring-definable, even
with arbitrary bounded parameter tuples, despite the one-step map being
uniformly definable. An assertion such as `exists t, T^t(1,1)=(x,y)` has
smuggled in variable-length iteration/transitive closure. A fixed number
of iterations is definable; a number growing with `p` is not justified.
A variable-free sentence with the tested residue named as a constant is
just a one-free-variable formula in disguise. Allowing `p`-many variables,
second-order relation quantifiers, or a new orbit/iteration symbol changes
the language and evades CDM's hypotheses.

For comparison the literal polynomial map `(x,y)->(x+1,(x+1)y)` has
`T^p(x,y)=(x,(x^p-x)y)`, which kills every nonzero ordinate at
`F_p`-rational base points. It is not (14); the skipped boundary is
essential.

Even the unmarked difference dynamics cannot distinguish the desired
support. For any length-`q` multiplier word `a_t in F_p^*` with product
`-1`, the skew product `(t,y)->(t+1,a_t y)` is fibrewise conjugate to
any other such word: choose `b_(t+1)/b_t=a'_t/a_t`. The target `y=1`
is changed to a phase-dependent target under this conjugacy. Over
`k=algebraic_closure(F_p)`, the rank-one periodic difference module has
Picard--Vessiot ring `k^(Z/2qZ)` over `k^(Z/qZ)` and Galois group
`mu_2`, independently of the multiplier word. For example, the artificial
word with all multipliers 1 except a final -1 has half-window support 2;
another word with the same product can have support `q`. These are not
factorial words and do not rule out a *marked* arithmetic difference method.

## 7. Special functions and the exact first-hit gap

The polynomial `F_p(t)=sum_(n=0)^(p-1)n! t^n` obeys

\[
 t^2F_p'(t)+(t-1)F_p(t)+1=0.                               \tag{15}
\]

With `delta=t^2 d/dt` and `L=delta+(t-1)`, characteristic-`p` operator
identities give

\[
 \delta^p=0,\quad \delta^{p-1}(t-1)=-t^p,\quad L^p=-1.      \tag{16}
\]

Thus `L` is invertible on `F_p(t)` and `F_p=L^(p-1)(1)` is the unique
rational solution of `LF=-1`; the rank-one p-curvature is nonzero. This
is an exact, fixed differential equation, but it quantifies over the
infinite field `F_p(t)`, not over a fixed-dimensional family of field
points. `deg F_p=p-1`, the iteration in (16) has length `p-1`, and the
factorials are its **coefficients**, not its values at `t=n`. Variable
coefficient extraction is not supplied by a bounded ring formula.

Morita's continuous `p`-adic gamma function provides another exact
universal-looking description. Its reduction depends only on the residue
of the input, since `Gamma_p(n+p) == Gamma_p(n) (mod p)` for integers by
Wilson and then by continuity. For `0<=n<p`,

\[
 \overline{\Gamma}_p(n+1)=(-1)^{n+1}n!.                       \tag{17}
\]

The signed graph is unconditionally non-definable by Section 3. Therefore
no description of these reductions in a language whose induced residue-field
relations are uniformly pure-ring definable with bounded parameters can
supply this graph. An adelic or analytic language with gamma or a large
function symbol added need not have that residue-field property; CDM cannot
be applied without proving it. Removing the sign in (17) also requires
least-residue parity, which already encodes the forbidden order.

For the exact original question choose a uniform random target
`a in F_p^*` and define

\[
 R_p(a)=\#\{1\le n\le q:f_n=a\},\qquad
 \tau_a=\inf\{1\le n\le q:f_n=a\},
 \quad\inf\varnothing=\infty.
\]

Then

\[
 \Pr(\tau_a>q)=\Pr(R_p(a)=0)=1-a_p/q.                        \tag{18}
\]

So a first-hit limit `Pr(tau_a>q)->e^(-1)` is *equivalent* to the Spec;
`R_p(a) => Poisson(1)` is a stronger sufficient conjecture, not a known
fact and not necessary. Alternatively, the still stronger fixed
factorial-moment estimates

\[
 \frac1q\sum_a {R_p(a)\choose k}\longrightarrow\frac1{k!}
 \quad(k=1,2,\ldots)                                         \tag{19}
\]

would suffice by Bonferroni, with the order of limits `p->infinity` first
and then `k->infinity`. They are unproved, already for the Poisson-scale
second moment. Convergence in distribution alone does not imply convergence
of higher moments without uniform integrability.

A true, weaker Poisson theorem is available on coarse multiplicative
quotients. Let `m|q`, `m->infinity`, and `m=p^o(1)`. On any one full
orbit of (14), take a uniform starting phase and a fixed coset of an
index-`m` subgroup. The number of visits in the next `floor(t m)` steps
converges to `Poisson(t)` for each fixed `t>=0`; disjoint time windows have
independent limiting counts. The same is true after conditioning the
starting state to lie in the target coset. The proof in
`Submission/SkewProductDynamics478.md` expands fixed joint events in
multiplicative characters, uses Weil bounds for non-power products of
consecutive linear factors, and a shifted factorial character-sum bound
`p^(7/8+o(1))`; summing over `m^k=p^o(1)` offset tuples gives the factorial
moments. These are phase-averaged quotient targets. At the singleton scale
`m=q`, the known error is much larger than the main term. Moreover a
single orbit has period `2q`, so a full exponential law at all rescaled
times is actually impossible on that scale. Neither observation rules out
(18) or a first-hit law on `[0,1]`.

The phase sensitivity can be written exactly. Set `a_t=t+1` for
`t in Z/qZ`, and

\[
 R_t=\min\{h\ge1:\prod_{j=0}^{h-1}a_{t+j}=1\}.
\]

Counting last occurrences of values in the specified half-window gives

\[
 a_p=\sum_{n=1}^{q}1_{\{R_{n\bmod q}>q-n\}}.               \tag{20}
\]

A **sufficient, unproved** phase-sensitive singleton return theorem is

\[
 \frac1q\#\{t:t/q\in I,\ R_t>\lfloor sq\rfloor\}
 \longrightarrow |I|e^{-s}
 \quad(I\subset[0,1],\ 0\le s\le1).                         \tag{21}
\]

Riemann approximation in (20) would yield `1-1/e`. A phase-averaged law
without joint control of `t/q` is not enough; indeed at `p=101` the
windows `0!,...,99!` and `1!,...,100!` have 63 and 64 values. One genuine
short-return estimate follows from fixed-gap degree bounds: for `H<=q`,

\[
 \#\{t:R_t\le H\}\le H^2.                                  \tag{22}
\]

For a gap `h`, there are at most `h` nonwrapping roots of a degree-`h`
polynomial, and at most `h-1` wrapped phases; sum over `h<=H`. In
particular a uniform phase has no return in `o(sqrt(p))` steps with
probability tending to one, but this does not reach the `q` scale.
At fixed lag two, the actual number of phases with `R_t=2` is
`1+(5/p)`, so uniform iid-like estimates at *each* fixed lag are already
false; this does not contradict a macroscopic Poisson marginal.

## 8. Verification and references

`python3 Submission/check_definability_dynamics_478.py` checks the finite
ratio property, actual skipped orbit, parity/order identity, generating
ODE, p-curvature on Laurent monomials, graph evaluation-matrix ranks,
disjoint fixed-gap roots, exact symbolic determinant degrees, and the image
witnesses above. It checked 78 odd primes through 401, 788 graph-rank
assertions, 72 disjoint-root implications, and 160 determinant identities.
For `x^2+1` and `x^3+2` it found 105 primes through 5000 for the witness
`1/120`; it checked eight simultaneous exclusions through 401 after adding
`1/(x^2+1)^2`, and 25 primes through 401 with multiple distinct missed Wilson
witnesses. These finite checks do not replace any proof or asymptotic theorem.

`lake env lean Submission/DefinabilityParity478.lean` and
`lake env lean Submission/DefinabilityFactorialRatios.lean` both compile;
neither file, nor its imported `CollisionBounds.lean`, uses `sorry` or a
new axiom. `#print axioms` for the parity, quotient-surjectivity, and
Spec-form cardinality theorems reports only `propext`, `Classical.choice`,
and `Quot.sound`. The model-theoretic, Chebotarev, character-sum, and
Poisson claims in this note are mathematical proofs using the cited
external results; they have not been formalized in Lean.

Main sources: CDM via Kowalski `math/0504316`; pseudofinite algebraic
boundedness via Walsberg--Ye `2103.06919`; Ax/Chebotarev via
`math/0207163`, `0909.2189`; factorial character sums via
`math/0403422`; Morita gamma via `1304.3321`; the all-prime image lower
bound via `2204.01153`. All are available under `/corpus/src`.
