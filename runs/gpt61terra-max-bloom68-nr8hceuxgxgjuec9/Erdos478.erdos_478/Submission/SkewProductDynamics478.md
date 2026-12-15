# Erdős 478 through a skipped-base skew product

## Status and the main result

For an odd prime put `q=p-1`, `G=F_p^*`, `f_n=n! (mod p)`, and
`A={f_1,...,f_q}`. Erdős 478 asks whether `|A|/p -> 1-1/e` **over all
primes**. Nothing below proves or disproves this, nor gives a fixed-ε
support deviation for the actual factorials. `Submission/Spec.lean` was
not changed. No claim of literature-wide novelty is made for the following
new-looking local-quotient statement.

There is, however, an unconditional Poisson **first-hit and return theorem
on a growing quotient**, which genuinely applies to a single skew-product
orbit and a fixed target coset. If `m|q`, `m -> infinity`, and
`log m/log p -> 0`, then, on any one of the actual length-`2q` orbits, a
uniformly selected phase sees visits to any fixed multiplicative coset of
index `m` in the next `floor(t m)` steps with limiting distribution
`Poisson(t)`. The same holds when the starting phase is conditioned to be
in that coset. It even holds for starting phases restricted to any interval
of at least `p^(7/8+ε)` phases. Section 2 proves this from character sums;
it is not an invocation of a mixing theorem. It is nonvacuous by Dirichlet:
for each growing `m`, choose a sufficiently large prime `p=1 (mod m)`.

This does **not** cover the singleton target, for which `m=q`, nor does it
fix the distinguished phase `x=1`. At the singleton scale the natural
full exponential law for all times is in fact impossible because the system
has period `2q`. The exact phase-sensitive identity in Section 3 isolates a
possible sufficient first-return estimate for the original density.

The operator calculations, the marked zeta identity, explicit countermodels,
and the difference-Galois calculation below give precise no-go results for
several tempting transfers. They do not rule out a future proof that uses
additional arithmetic of the *marked* factorial cocycle.

## 1. The precise finite dynamics

The literal map `T_raw(x,y)=(x+1,xy)` over `F_p` is not periodic on nonzero
`y`: for every `x in F_p`, `T_raw^p(x,y)=(x,0)`. Its only periodic rational
points are the `p` points with `y=0`, one `p`-cycle, so its rational-point
dynamical zeta function is `(1-z^p)^(-1)`. The asserted sign monodromy is
therefore for a **modified skipped-base map**, not this raw polynomial map.

Index the nonzero bases by `t in Z/qZ`, with multiplier `a_t=t+1` using
representatives `t=0,...,q-1`; in particular after `a_(q-1)=-1` the next
multiplier is 1. Put

\[
 T(t,y)=(t+1,a_t y),\qquad (t,y)\in (\mathbb Z/q\mathbb Z)\times G.
\]

Wilson gives `T^q(t,y)=(t,-y)`. Every orbit has length `2q`; there are
`q/2` orbits. On the orbit through `(0,1)`, the ordinates at times
`1,...,q` are exactly `1!,...,q!`. At times `q+j` they are the negatives
of those at times `j`. Hence the full orbit range is

\[
 S=A\cup(-A).
\]

A rotation along a given full orbit does not change its ordinate set; a
change of the starting ordinate multiplies it by a constant. Thus full
ranges for different phases with ordinate reset to 1 are **multiplicative
translates**, not literally the same labeled subset. Their cardinalities
are the same. None of this makes a `q`-step range rotation-invariant.
Indeed for the genuine factorials at `p=101`, `0!,...,99!` have 63 values
and `1!,...,100!` have 64.

Averaging over initial ordinates is valid at the **fixed** factorial phase:
for uniform `Y in G`, with the target ordinate 1,

\[
 \Pr(\exists 1\le j\le q:Y f_j=1)=|A|/q.                    \tag{1}
\]

Equivalently, fix the factorial orbit and choose a uniform target `a in G`.
Although random `Y` ranges over different full orbits, (1) is exactly the
single-orbit random-target question by multiplicative equivariance.
Averaging over starting **base phase** instead gives an average over
rotated `q`-windows; that is a different quantity.

## 2. A Poisson law for slowly growing quotient targets, on one orbit

Let `m=m(p)|q`, `m -> infinity`, and `m=p^{o(1)}` along any sequence of
odd primes. Let `theta:G -> mu_m` be a multiplicative character of exact
order `m`; its fibres are the cosets of an index-`m` subgroup. Pick any
length-`2q` orbit `O`, and any `beta in mu_m`, both allowed to vary with
`p`. For a starting state `z in O`, write

\[
 N_z(t)=\#\{1\le j\le \lfloor tm\rfloor:
               \theta(y(T^j z))=\beta\}.
\]

### Theorem

For each fixed `t>=0`, with `z` uniformly distributed on **that one orbit**,

\[
 N_z(t)\ \Longrightarrow\ \mathrm{Poisson}(t),\qquad
 \Pr(N_z(t)=0)\longrightarrow e^{-t}.                       \tag{2}
\]

The conclusions are uniform in `O` and `beta`. Counts in finitely many
fixed disjoint rescaled time intervals converge jointly to independent
Poisson variables with the corresponding interval lengths. Moreover,

\[
 \mu_O\{\theta(y)=\beta\}=\frac{1+o(1)}m,
\]

and all of the above conclusions also hold for `z` uniform on the subset
of `O` whose current ordinate is in the target coset. Thus the *Palm first
return* satisfies the same exponential law, with the appropriate
normalization `1/m`.

The theorem remains valid if the base phase `t_0` is restricted to any
interval in `{0,...,q-1}` containing at least `p^(7/8+ε)` phases, for any
fixed `0<ε<1/8`, and one chooses the starting states with those phases
from either half of `O`. This includes all macroscopic phase intervals.
No independence of initial ordinate and phase is assumed.

**Proof.** First use the single orbit through `(0,1)` and its first half,
where the ordinate at phase `t_0` is `f_(t_0)`. Let `L=O(m)` and take
arbitrary distinct offsets `0<=d_1<...<d_k<=L`. For `t_0<=q-L`,
character orthogonality expands joint quotient events in terms of

\[
 \theta(f_{t_0})^E\,\theta(P_{\bf e}(t_0)),\quad
 E=\sum_i e_i\pmod m,\quad
 P_{\bf e}(X)=\prod_{r=1}^{L}(X+r)^{E_r},\quad
 E_r=\sum_{i:d_i\ge r}e_i\pmod m.                            \tag{3}
\]

Here each `e_i` and `E_r` is represented in `{0,...,m-1}`. If `E=0` and
`e` is not the zero vector, at least one `E_r` is nonzero: the partial
sums on the nonempty intervals between the distinct `d_i` recover every
positive-offset `e_i`, and the sum recovers a possible `d_i=0` entry.
The roots `-1,...,-L` are distinct, so `P_e` is not an `m`-th power.
The complete multiplicative and additive-twisted Weil bounds, followed
by interval completion, give a bound `O(L sqrt(p) log p)` for its sum
over any interval. This bound depends on the number of distinct roots,
not on the possibly large multiplicities.

If `E != 0`, use a shifted factorial character sum. For an interval `I`,
a polynomial `P` supported on at most `L` distinct roots, and a shift
length `K` chosen much larger than `L`, write

\[
 W=\sum_{n\in I}\theta(f_n)^E\theta(P(n)).
\]

Take `K=floor(p^(1/4))` and, after losing `O(K+L)` boundary terms, average
shifts `h=0,...,K-1`. Cauchy and the recurrence for `f_(n+h)` reduce
cross-terms `u<h` to interval sums of the character of

\[
 \frac{P(X+h)}{P(X+u)}\prod_{r=u+1}^{h}(X+r)^E.             \tag{4}
\]

The rational function (4) is not an `m`-th power when `h-u>2L`: its gap
contains more roots than the at most `2L` roots or poles from the two
shifts of `P`, so a root remains with exponent `E != 0 (mod m)`. Its
number of roots and poles is `O(K+L)`. The `O(K(L+1))` close pairs are
bounded trivially; all others are bounded by `O((K+L)sqrt(p) log p)` by
Weil and completion. If `N=|I|`, this gives

\[
 |W|\ll K+L+N\sqrt{\frac{L+1}{K}}
            +\sqrt{N(K+L)\sqrt p\log p}
       \ll p^{7/8+o(1)}.                                   \tag{5}
\]

The bound is uniform in the character, exponents, offsets, interval and
`beta`; the `o(1)` uses only `L=p^{o(1)}`. This is the standard
shift-and-Weil mechanism of Garaev--Luca--Shparlinski, with the number of
roots allowed to grow subpolynomially. The nonzero-base wrap affects only
`O(L)` starting phases. Thus, for **every fixed k**, uniformly in distinct
`d_i<=L`, prescribed `beta_i`, and intervals `I`,

\[
 \#\{t_0\in I: \theta(y_{t_0+d_i})=\beta_i\ (1\le i\le k)\}
 =\frac{|I|}{m^k}+O(p^{7/8+o(1)}).                          \tag{6}
\]

On the second half of the orbit the ordinates are negated, and an
arbitrary orbit multiplies them by a constant, so uniformity in the target
labels makes (6) valid for every orbit and either half. The error is still
`o(|I|/m^k)` when `|I|>=p^(7/8+ε)`.

For `L=floor(tm)`, sum (6) over ordered distinct `k`-tuples of positive
observation times. The `k`th falling factorial moment of `N_z(t)` is
`(L)_k/m^k+o(1) -> t^k`. Mixed factorial moments for disjoint time
intervals factor in the same way, proving the asserted Poisson limits.
To condition on `theta(y(z))=beta`, include offset 0 in (6): its
probability is `1/m+o(1/m)`, and the error in each conditional factorial
moment is still `o(1)` because `m^{k+1}=p^{o(1)}`. This also proves the
Palm statement. □

The same calculation gives a **fixed-accuracy**, not asymptotically exact,
extension to some polynomial-size quotients. More explicitly, the error in
(6) divided by `q` is

\[
 O\!\left(p^{-1/8}(\sqrt{L+1}+\sqrt{\log p})
       +\frac{L\log p}{\sqrt p}+\frac{p^{1/4}+L}{p}\right)
\]

when `L<=p^(1/4)/3`. For any fixed `alpha<1/68`, if `m|q`,
`m->infinity`, and `m<=p^alpha`, this makes the first seven factorial
moments at time `L=m` converge to those of `Poisson(1)`, both for a uniform
phase and for a phase conditioned to be in the fixed target coset. In the
conditioned case the error at order `k` is bounded by a constant times
`m^(k+1)` times the displayed expression. Bonferroni therefore gives,
uniformly over all orbits and target cosets,

\[
 \sum_{j=0}^{7}\frac{(-1)^j}{j!}-o(1)
 \le \Pr(\tau>m)\le
 \sum_{j=0}^{6}\frac{(-1)^j}{j!}+o(1).
\]

The endpoints are `0.36785714...` and `0.36805556...`. This is a
fixed-accuracy **quotient-target** statement, not a fixed-ε deviation or a
proof for the singleton factorial support. The exponent depends on the
number of moments retained; no fixed positive exponent yields the full
Poisson theorem by this argument.


There is a complementary **typical-window** consequence. Fix `s>=0`;
for each phase `u` let `H_u^(s)(k)` be the fraction of quotient labels
attained exactly `k` times by the next `floor(sm)` ordinates. Then, for
each fixed `k`,

\[
 \frac1q\sum_{u=0}^{q-1}
 \left(H_u^{(s)}(k)-e^{-s}s^k/k!\right)^2\longrightarrow0.    \tag{7}
\]

To prove (7), choose two independent uniform target labels. The
factorial-moment calculation using (6) gives two independent Poisson limits:
time tuples with no common position give the independent main term, while
those with a common position contribute `O(1/m)+o(1)`. The mean and second
moment of `H_u^(s)(k)` therefore converge to the Poisson mass and its square.
Multiplying all values in a window by its actual starting ordinate merely
permutes quotient labels, so (7) holds on each individual orbit.

These are local-window results. They do not say that the one window
`1!,...,q!` has a Poisson singleton occupancy. Indeed, for such small
`m`, the whole factorial image already meets **every** quotient coset for
large `p`: the known uniform bound
`sum_(n=1)^q chi(n!) << p^(7/8)(log p)^(1/4)` for nonprincipal `chi` gives
`N_c=q/m+O(p^(7/8)(log p)^(1/4))` for each coset. This classical corollary
is much weaker than a positive-proportion lower bound for `|A|`, and it is
not claimed as a new solution.

## 3. Exact return identities and the phase-sensitive missing estimate

For phase `t`, let

\[
 R_t=\min\{h\ge1: a_ta_{t+1}\cdots a_{t+h-1}=1\}.
\]

The multipliers are cyclic, `R_t<=2q`, and this return time is independent
of the initial ordinate. For the specified factorial window, count the
last occurrence of each value:

\[
 \boxed{\ |A|=\sum_{n=1}^{q}
       1_{\{R_{n\bmod q}>q-n\}}
       =1+\sum_{t=1}^{q-1}1_{\{R_t>q-t\}}.\ }              \tag{8}
\]

Consequently a sufficient (not necessary) genuine route to Erdős 478 is
the **phase-sensitive** singleton return estimate

\[
 \frac1q\#\{t:t/q\in I,\ R_t>\lfloor sq\rfloor\}
       \longrightarrow |I|e^{-s}                             \tag{9}
\]

for every fixed interval `I subset [0,1]` and every `0<=s<=1`. Riemann
approximation in (8) then gives
`|A|/q -> integral_0^1 e^{-(1-u)}du=1-1/e`. The quotient theorem proves an
analog of (9) with return scale `m=p^{o(1)}`, but it does not approach
`m=q`.

The natural stationary average has a different exact formula. Let `F_L`
be the probability, for a uniform state in all `q^2` states, that the
next `L` ordinates, including the present ordinate, avoid 1. Then

\[
 \boxed{\ F_L=1-\frac1{q^2}\sum_{t=0}^{q-1}\min(L,R_t),\qquad
          \sum_t R_t=q|S|.\ }                                \tag{10}
\]

To see this, at a fixed phase and uniform ordinate, the number of initial
ordinates whose `L`-window hits 1 is the number of distinct cocycle values
in that window. Count these by their last occurrence, sum over phases, and
use `sum_(j=0)^(L-1) 1_{R>j}=min(L,R)`. For `L>=2q`, (10) is constant,
`F_L=1-|S|/q`. An exponential law for **all** rescaled times is therefore
impossible on the singleton scale, regardless of `|S|`. On one orbit with
a fixed target, survival at time `2q` is actually either 0 or 1, according
to whether that orbit meets the target. An exponential law only on `[0,1]`,
or the phase-sensitive (9), is not ruled out.

Formula (10) sees only the multiset of the `R_t`, whereas (8) also sees
how the return times are paired with the phase. Section 5 gives a
permutation-cocycle example in which two half-windows of the **same orbit**
have support densities tending to 1/2 and 1; rotating the phase preserves
(10). Thus stationarity or a phase-averaged first-hit law does not by itself
supply (9) or the distinguished window.

Some genuine short-return arithmetic is easy. A length-`h` nonwrapping
product equal to 1 is a root of a degree-`h` polynomial, and there are at
most `h-1` wrapped phases. Hence

\[
 \#\{t:R_t\le H\}\le H^2.                                  \tag{11}
\]

In particular, short-return clustering is negligible for `H=o(sqrt(q))`.
At exactly two steps, with `(5/p)` the Legendre symbol,

\[
 \#\{t:R_t=2\}=1+(5/p).                                    \tag{12}
\]

The sole wrapped product is `-1`; the remaining roots satisfy `x(x+1)=1`.
For infinitely many primes the count in (12) is 0 and for infinitely many
it is 2, not `1+o(1)`. This rules out a naive pointwise `1/q` estimate at
each fixed lag, but does not rule out a Poisson law on the `q`-scale. The
polynomial-degree bounds become trivial for gaps proportional to `q`.

## 4. Gauge conjugacy, marked traces, and dynamical zeta functions

Let `U f(t,y)=f(T(t,y))`. On the multiplicative character `chi` in the
ordinate, `U` acts on phase functions as

\[
 U_\chi v(t)=\chi(a_t)v(t+1).
\]

Choose `lambda_chi^q=chi(-1)` and put
`d_t=chi(f_t) lambda_chi^(-t)`. With `D=diag(d_t)` and `B` the cyclic
shift,

\[
 \boxed{\ U_\chi=D^{-1}(\lambda_\chi B)D.\ }                \tag{13}
\]

The gauge is unitary. Its spectrum consists of all roots of
`z^q=chi(-1)`, with no spectral gap. The factorial-dependent information
is in the eigenvectors/observable, not in these eigenvalues. In particular

\[
 \operatorname{tr}U^n=\begin{cases}q^2&2q\mid n,\\0&\text{otherwise},\end{cases}
 \qquad \zeta_T(z)=(1-z^{2q})^{-q/2}.                      \tag{14}
\]

The same holds for **any** ordering of all elements of `G` as the
multipliers. More generally, two length-`q` multiplier words `a_t,a'_t`
with the same product are conjugate by `(t,y)->(t,b_t y)`, where
`b_(t+1)/b_t=a'_t/a_t`. A horizontal target `y=1` becomes a moving graph
under this conjugacy, so the conjugacy does not preserve the marked
first-hit question.

There is an exact marked trace formula, but it exposes rather than solves
the arithmetic problem. Let `D_v` multiply by `v` on the target `y=1`
and by 1 elsewhere; put `K_v=U D_v`, let `J f(t,y)=f(t,-y)=U^q f(t,y)`,
and let `P_0` project to base phase 0. If
`r(a)=#{1<=n<=q:f_n=a}`, then

\[
 \boxed{\frac1q\operatorname{tr}(P_0K_v^qJ)
       =\frac1q\sum_{a\in G}v^{r(a)}.\ }                    \tag{15}
\]

Indeed `K_v^q J` is diagonal, and at `(0,y)` its entry is `v` raised to
the number of `j=1,...,q` for which `y f_j=1`. The value at `v=0` is
exactly `1-|A|/q`. Thus a *phase-projected, sign-twisted, marked* trace
would prove 478 if one could estimate it; the unmarked spectrum (13)-(14)
does not estimate it.

For a full `2q`-orbit `O`, let `N_O` be the number of visits to `y=1`.
The fully marked determinant is

\[
 \det(1-zK_v)=\prod_O(1-z^{2q}v^{N_O}),\qquad
 \frac{\operatorname{tr}(K_v^{2q})}{q^2}
 =\frac1q\sum_{a\in G} v^{r(a)+r(-a)}.                     \tag{16}
\]

Setting `v=0` yields the open-system determinant and zeta function

\[
 \det(1-zK_0)=(1-z^{2q})^{(q-|S|)/2},\qquad
 \zeta_{T,\,y\ne1}(z)=(1-z^{2q})^{-(q-|S|)/2}.              \tag{17}
\]

This is an exact signed-range identity, not an independent bound on it.
On every orbit that meets the hole, `K_0` is nilpotent; on an untouched
orbit it is a `2q`-cycle. Thus its spectral radius is 0 or 1 depending on
whether any untouched orbit exists. Even when it is 0, large nonnormal
Jordan blocks can give nontrivial survival on the relevant growing time
scale. In fact, in the quotient theorem of Section 2 all orbits eventually
meet each quotient target, so the quotient-hole operator is nilpotent,
while its survival at time `floor(tm)` still tends to `e^{-t}`.

Even complete Poisson information in the full signed trace is
insufficient without a sign-splitting estimate. If `r(a)+r(-a)` had
empirical law `Poisson(2)`, then elementary pairwise counting would yield
only

\[
 \frac{1-e^{-2}}2\le\liminf\frac{|A|}{q}
 \le\limsup\frac{|A|}{q}\le 1-2e^{-2},                    \tag{18}
\]

that is, approximately `[0.4323,0.7293]`, which contains `1-1/e`.
A possible sufficient marked route would be

\[
 \frac1{q^2}\operatorname{tr}(K_{1/2}^{2q})\to e^{-1},\qquad
 \frac1q\sum_a\bigl(1_{r(a)=0}-2^{-r(a)-r(-a)}\bigr)\to0. \tag{19}
\]

The first term is the `v=1/2` case of (16); the second is a nontrivial
half-orbit thinning estimate, not a consequence of (14) or (16).
Poisson(2) signed counts would imply the first limit, but are not necessary.

Wilson also gives the exact signed relation
`r(a)+r(-a)=r(a^-1)+r(-a^-1)`. It does not force the thinning in (19):
on a generic four-orbit, take `M~Poisson(2)` and either the count vector
`(M,0,M,0)` or `(ceil(M/2),floor(M/2),ceil(M/2),floor(M/2))`; in either
case flip a fair coin independent of `M`, and swap both pairs if it is
heads. Each coordinate then has mean one, both models have the same signed
counts and satisfy the relation, but they attain respectively the two
bounds in (18). These are abstract occupancy models, not factorial
trajectories. Conversely independent
`X,Y~Poisson(1)` and `(X,Y,X,Y)` satisfy the relation and have the desired
Poisson(1) marginals. Thus the Wilson constraint neither forces nor
refutes the conjectured marginal law.

## 5. Concrete failures of spectral and averaging transfers

All examples here are **artificial multiplier words**, not factorials.
They show exactly which limited hypotheses are insufficient.

### 5a. Same signed range and exact Wilson reflection, different densities

Let `q=4r`, `d=q/2=2r`, and work additively in `Z/qZ`. Write prefix
exponents `s_0=0,s_q=d`, and increments `v_i=s_i-s_(i-1)`. Fix a primitive
root `g`; `g^(v_i)` are the multiplier word and `g^(s_i)` its ordinates.
The exact Wilson reflection is

\[
 v_{q+1-i}=v_i+d,\qquad s_i+s_{q-i}=(i+1)d\pmod q.          \tag{20}
\]

*Low word:* take `s_(2k-1)=0`, `s_(2k)=k` for `1<=k<=d`. Then
`v_(2k-1)=1-k`, `v_(2k)=k` is a permutation of `Z/qZ`, `v_1=0`, and
(20) holds. The `q` observed ordinates have `d+1` distinct values, while
their signed range has all `q` values.

*Higher word:* put

\[
 s_{2k+1}=k\ (0\le k<r),\quad s_{2k}=d-k\ (1\le k\le r),
 \quad s_{q-n}=(n+1)d-s_n\ (1\le n<d),\quad s_q=d.
\]

The first `d` increments form a transversal modulo `d` (their residues are
`0,2,4,...,d-2` and the odd residues), and their reflected increments
supply the other element of each pair. Thus they too are a normalized
permutation, satisfying (20). The first-half prefix values form
`{0,...,d-1}`; the reflected and endpoint values add exactly `r` new
values, so the observed support is `3r=3q/4`. Its signed range is again
all `q` values.

For infinitely many actual prime moduli `p=1 (mod 4)`, both artificial
words therefore have the same normalized multiplier multiset, Wilson
reflection, full signed support, unmarked spectrum and zeta function, but
half-window densities tending respectively to `1/2` and `3/4`, on opposite
sides of `1-1/e`. They fail the defining arithmetic order `a_t=t+1`;
there is no contradiction with 478.

### 5b. A linear-size phase-averaging gap on the same orbit

For any even `q=2d`, let `v_0,...,v_(d-1)` be the graceful list
`0,d-1,1,d-2,...`. Set the first `q+1` prefix exponents to

\[
 (s_0,...,s_q)=(0,v_0,v_1,...,v_{d-1},v_{d-2},...,v_0,d).
\]

Their `q` increments are a permutation of `Z/qZ`, beginning with 0;
extend by `s_(q+j)=s_j+d`. The window at times `1,...,q` has `d+1`
values, while the length-`q` window starting at time `d` has `q-1`.
The same orbit, same full signed range and same phase-averaged laws
therefore have a gap `(1/2+o(1))q` between the two half-window sizes.
This example need not satisfy the additional reflection (20).

### 5c. Unmarked dynamics does not even determine the signed support

For completeness, there is also a normalized permutation word with
`|S|=O(sqrt(q))`. Put `d=q/2`, `h=ceil(sqrt(d))`, and

\[
 B=\{0,-1,...,-(h-1)\}\cup\{h,2h,...,\lfloor d/h\rfloor h\}\cup\{d\}
 \subset\mathbb Z/q\mathbb Z.
\]

For every `1<=a<d`, write `a=uh+v`, `0<=v<h`, and place the two directed
edges `-v -> uh` and `uh -> -v` in `B`; their increments are `a,-a`.
Add the edge `0 -> d` and a zero loop at 0. These edges form a weakly
connected directed graph, balanced except for start 0 and end `d`; its
Euler trail starts with the zero loop. All `q` increments are distinct,
and all prefix exponents stay in `B`. Thus `|A|<=|B|` and
`|S|<=2|B|=O(sqrt(q))`. Conversely, the graceful list of length `q`, with
an initial zero loop, gives a multiplier permutation with `|A|=|S|=q`.
Both cocycles have identical (13)-(14). This is consistent with, and not
claimed to supersede, Lev's known small-partial-sums construction.

## 6. Mixing and difference Galois

The full system, and each individual orbit with uniform measure, is an
invertible finite rotation and is not mixing. Its Koopman operator is
unitary with nonconstant eigenfunctions. In fact, if `B` has measure 1/2
and `A=T^{-n}B`, then
`|mu(A intersect T^{-n}B)-mu(A)mu(B)|=1/4` for every `n`. The ordinate
process generates the state from two consecutive ordinates, since their
ratio is the current multiplier. Standard alpha-mixing hitting-time
results therefore do not apply to this array of systems. They also often
include an additional normalization/extremal-index factor, so one may not
silently assume parameter 1. Target-specific arithmetic decorrelation for
lags below the period is not ruled out; Section 2 establishes it on coarse
quotients by a different method.

For the periodic rank-one difference module one can calculate the Galois
group directly. Let `k=algebraic closure of F_p`, `R=k^(Z/qZ)` with
`(sigma f)(t)=f(t+1)`, and consider

\[
 \sigma Y=aY,\qquad a(t)=t+1.
\]

Its Picard--Vessiot ring is `k^(Z/2qZ)`: take `Y(t)` to be the cumulative
product, so `Y(t+q)=-Y(t)`. It is generated by `Y,Y^-1` over `R`, has
constants `k`, and is sigma-simple because the `2q` components form one
cycle. Its difference automorphisms over `R` are exactly `Y -> +/-Y`;
the Galois group is `mu_2`. This holds for **every** multiplier word with
product `-1`. Thus the unmarked rank-one difference-module class and its
Galois group cannot distinguish the examples in Section 5.

This is not a no-go theorem for all richer arithmetic Galois methods. On
the rational-function base with `sigma(x)=x+1`, one has instead

\[
 \sigma^p(Y)=(x^p-x)Y.
\]

The scalar is zero at every `x in F_p`, and this raw system is not the
skipped nonzero-base permutation. A generic difference-Galois statement
cannot simply be specialized at these singular points to obtain (9); it
would need extra marked, uniform arithmetic estimates.

## 7. A precise microscopic lift that remains open

Let `H<=G` have index `m=p^{o(1)}`, put `b=|H|=q/m`, and write
`N_c=#{n:1<=n<=q, f_n in c}` for the coset counts. The known factorial
character sum gives `N_c=b(1+o(1))` uniformly. A sufficient, **unproved**
lift from quotient to individual residues is, for each fixed `k>=2`,

\[
 \sum_{a\in G}{r(a)\choose k}
 =b^{1-k}\sum_{c\in G/H}{N_c\choose k}+o(q).                \tag{21}
\]

The right side is `q/k!+o(q)`. All such estimates imply Poisson(1)
binomial moments and hence `|A|/q -> 1-1/e` by Bonferroni. Already `k=2`
requires the sharp collision count `sum_a binom(r(a),2)=q/2+o(q)`, not
provided by the quotient theorem, unmarked zeta, or standard mixing. The
`k=2` estimate alone would not determine the support. Equation (21) is a
concrete arithmetic target, not a proved step or an assertion that the
support conjecture itself implies Poisson moments.

The need for a lift is literal: the **entire** quotient word does not
fix the microscopic support. Since `N_c=b(1+o(1))` uniformly, choose one
representative in each coset and lift every `theta(f_n)` to that
representative; after enforcing `z_1=1` and `z_q=-1`, this gives at most
`m+2=o(q)` distinct lifts. Alternatively, assign distinct lifts within
each coset until its `b` values are exhausted. This gives
`sum_c min(N_c,b)=q-o(q)` distinct values, while still enforcing the two
endpoints. In both cases set `z_0=1` and multipliers `w_i=z_i/z_(i-1)`;
then `w_1=1`, their product is `-1`, and `theta(w_i)=theta(i)` for every
`i`. Both synthetic skew products have exactly the same projected
quotient trajectories and all the Section 2 statistics, but radically
different individual-residue supports. Their multipliers need not be
permutations and do not satisfy the complete factorial recurrence, so this
is not a counterexample to a stronger arithmetic lift.

## References and checks

The cited sources were checked in the local arXiv corpus; external web DNS
was unavailable, so this is not an exhaustive or current novelty search.

* Garaev--Luca--Shparlinski, [*Character sums and congruences with n!*](https://arxiv.org/abs/math/0403422), especially the individual character-sum theorem and its shift/Weil proof; local source `/corpus/src/math_0403422/math0403422.tex`.
* Klurman--Munsch, [*Distribution of factorials modulo p*](https://arxiv.org/abs/1505.01198); Grebennikov--Sagdeev--Semchankau--Vasilevskii, [*On the sequence n! mod p*](https://arxiv.org/abs/2204.01153). The latter gives the known lower scale `(sqrt(2)+o(1))sqrt(p)`.
* Cobeli--Zaharescu, [*Factorials modulo p and the average of modular mappings*](https://arxiv.org/abs/2011.07582), explicitly distinguishes the Poisson conjecture for factorials from a theorem for averaged random maps.
* Abadi--Saussol, [*Hitting and returning into rare events for all alpha-mixing processes*](https://arxiv.org/abs/1003.4856); Haydn--Yang, [*Poisson law for returns of maps on compact manifolds*](https://arxiv.org/abs/1602.01923). Their mixing/geometric hypotheses do not hold automatically here.
* Antieau--Ovchinnikov--Trushin, [*Galois theory of difference equations with periodic parameters*](https://arxiv.org/abs/1009.1159), for difference rings with periodic components; the `mu_2` computation above is direct.

`python3 Submission/check_skew_product_478.py` checks the finite orbit,
renewal, sign-reflection, marked-trace, gauge, countermodel, Kummer and
shifted-nonpower identities for many small cases, and prints numerical
one-orbit fixed-target examples. Symbolic determinants and the twisted
trace were additionally checked at small primes. These calculations are
sanity checks, not substitutes for Weil's bound or the limiting proof.
