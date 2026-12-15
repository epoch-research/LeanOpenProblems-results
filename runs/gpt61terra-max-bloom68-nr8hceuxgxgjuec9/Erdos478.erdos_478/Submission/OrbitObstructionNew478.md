# Parity rectangles, occupation correlations, and reflected factorial paths

## Status and summary

Let `p` be an odd prime, `q=p-1`, `m=q/2`,

\[
 f_n=n!\pmod p\quad(0\le n\le q),\qquad
 A_p=\{f_n:1\le n\le q\}.
\]

The question in `Submission/Spec.lean` is whether `|A_p|/p` tends to
`1-1/e` through the primes. **This document neither proves nor disproves
that limit.** In particular, none of the synthetic words below is asserted
to be the factorial word. No finite computation is used as an asymptotic
argument, and no novelty claim is made about the literature.

The results are as follows.

1. Wilson's theorem gives a parity-refined **rectangle**, not just the
   previously known equality of two sign-pair multiplicities. On each
   four-element sign/inverse orbit, the even and odd multiplicities are
   independent when the target is chosen uniformly from that orbit. For
   `p = 3 (mod 4)` this yields an exact equality of the entire even-index
   multiplicity histograms in the square and nonsquare classes. It also
   gives an exact square/nonsquare table for the actual adjacent path.
2. There is an unconditional, sharp inequality for the three correlations
   between *missing* residues and their negatives, inverses, and negative
   inverses. If the Erdős support limit is true, the maximum of their
   deviations from the independent-Bernoulli predictions has limit inferior
   at least `0.01310238...`. This is an obstruction to a stronger **joint**
   independence model, not to the
   one-label Poisson law or to Erdős 478 itself. The sharpness proof is an
   explicit primal/dual certificate for a finite orbit LP.
3. Even a Poisson law for the separate even- and odd-anchor **orbit visit
   counts** would leave a sharp interval of possible support densities,
   `[0.532226..., 0.695495...]`, containing `1-1/e`. Both endpoints are
   attained by nonfactorial reflected words on the fixed Dirichlet family
   `p = 7 (mod 8)`. These words match the actual Legendre-symbol word at
   every index and satisfy the elementary orbit-graph edge caps, but
   deliberately fail the multiplier-permutation condition.
4. The duplication identity produces actual, pairwise uniform but
   deterministically dependent `d`-character triples on each fixed prime
   family `p = 1 (mod 4d)`. In the special family `p = 1 (mod 16)`, this
   holds for quartic characters at **every** index in the first half. These
   are rigorous multipoint character results, not support asymptotics.
5. On every sufficiently large prime `p = 3 (mod 4)` there is an explicit
   synthetic word with exact Wilson reflection, the actual midpoint and
   endpoints, **every adjacent multiplier used exactly once**, and the
   actual Legendre symbol at every index, whose support is at most
   `4 sqrt(p-3)+4`. Its lag-one Costas property and at least one of the
   true gap-two/gap-four collision bounds fail. Conversely, a random
   multiplier-permutation model with the same exact Wilson and pointwise
   Legendre data has the conjectured Poisson occupancy, but almost surely
   fails lag-one Costas. These results identify which remaining arithmetic
   constraints cannot be discarded.

All fixed congruence families mentioned are infinite by Dirichlet's theorem.
For the character estimates we use the standard Weil bound for nontrivial
multiplicative character sums. `Submission/Spec.lean` was not edited.

## 1. Exact parity rectangles for actual factorials

For `a in F_p^*` define multiplicities on the **inclusive** list `0,...,q`:

\[
 e(a)=\#\{0\le n\le q:n\text{ even},\ f_n=a\},\quad
 o(a)=\#\{0\le n\le q:n\text{ odd},\ f_n=a\}.
\]

The inclusive list is useful because its endpoints are paired. Since
`f_0=f_1=1`, its image is `A_p`. Wilson's theorem gives

\[
 f_n f_{q-n}=(-1)^{n+1},\qquad
 e(a)=e(-a^{-1}),\quad o(a)=o(a^{-1}).                    \tag{1}
\]

Call an orbit `O(a)={a,-a,a^(-1),-a^(-1)}` **generic** if its four elements
are distinct. At most two orbits are exceptional. On a generic orbit put

\[
 x=e(a),\quad y=e(-a),\quad z=o(a),\quad w=o(-a).
\]

Then (1) gives the exact table

\[
\begin{array}{c|cccc}
 &a&-a&a^{-1}&-a^{-1}\\ \hline
 e&x&y&y&x\\
 o&z&w&z&w\\
 e+o&x+z&y+w&y+z&x+w.
\end{array}                                                \tag{2}
\]

There is no endpoint correction on a generic orbit, so the last row is
also the multiplicity in `f_1,...,f_q`. If `U` is uniform on this *one
orbit*, `e(U)` and `o(U)` are independent, each with a two-point law.
Equivalently, for arbitrary functions `Phi,Psi`,

\[
 {1\over4}\sum_{b\in O(a)}\Phi(e(b))\Psi(o(b))
 ={\Phi(x)+\Phi(y)\over2}{\Psi(z)+\Psi(w)\over2},        \tag{3}
\]

and the orbit's total-multiplicity generating polynomial factors as

\[
 {1\over4}\sum_{b\in O(a)}t^{r(b)}
 ={(t^x+t^y)(t^z+t^w)\over4},\quad
 r(b)=\#\{1\le n\le q:f_n=b\}.                            \tag{4}
\]

The independence in (3) is **conditional on the particular orbit**; it
need not persist after averaging over different orbits. The table implies
`r(a)+r(-a)=r(a^(-1))+r(-a^(-1))`, but records the additional, actual
parity decomposition as well.

### 1.1 Square/nonsquare refinements

Let `chi` be the Legendre symbol. When `p = 3 (mod 4)`, the map
`a -> -a^(-1)` swaps squares and nonsquares. Thus (1) gives the following
exact equality, including `k=0` and including the exceptional orbit:

\[
 \#\{a:\chi(a)=1,\ e(a)=k\}
 =\#\{a:\chi(a)=-1,\ e(a)=k\}\quad(k\ge0).              \tag{5}
\]

In particular, the even-index image has exactly as many square as
nonsquare values. This concerns even indices in `0,...,q`; deleting index
0 can change a histogram at at most two labels. Odd reflection preserves
quadratic class, and does not by itself give the analogous odd histogram
identity.

There is also an exact adjacent-transition table. Orient every edge
`(f_(i-1),f_i)`, `1<=i<=q`, from its even-index endpoint to its odd-index
endpoint. For `s,t in {+1,-1}` let `C_(s,t)` count those edges whose even
and odd endpoint symbols are `s,t`. Reflection sends an oriented edge
with symbols `(s,t)` to one with symbols `(-s,t)`. Each odd occurrence
has two adjacent edges. Hence, for `p = 3 (mod 4)`,

\[
 C_{s,t}=\#\{1\le n<q:n\text{ odd},\ \chi(f_n)=t\},
 \qquad s,t\in\{\pm1\}.                                 \tag{6}
\]

All four entries are `q/4+o(p)`. The following standard estimate supplies
the last assertion and will also be used later: uniformly in an interval
`I subset [0,q]` and real `theta`,

\[
 \left|\sum_{n\in I}\chi(f_n)e^{2\pi i\theta n}\right|
 \ll p^{7/8}.                                                \tag{7}
\]

For completeness, here is the shift proof. Average shifts `0<=j<K`,
`K=floor(p^(1/4))`, extend the factorial-character word by zero past
`q`, and write `P_j(X)=prod_(r=1)^j(X+r)`. Boundary terms contribute
`O(K^2)` to `K` times the sum. Cauchy and the complete Weil bound give

\[
 K|S|\le \sqrt p\left(Kp+O(K^3\sqrt p+K^3)\right)^{1/2}+O(K^2).
\]

For `j>k`, the off-diagonal character has the distinct roots of
`prod_(r=k+1)^j(X+r)`; common zeroes cost `O(k)`. It is nontrivial, and
Weil gives `O((j-k)sqrt(p)+k)`. This proves (7). Use `theta=0,1/2`
to isolate either index parity on any interval.

## 2. A sharp support-level correlation obstruction

Write `M=F_p^* \ A_p`, let `U` be uniform on `F_p^*`, and define

\[
 z=\Pr(U\in M),\quad
 M_- =\Pr(U,-U\in M),\quad
 M_i=\Pr(U,U^{-1}\in M),\quad
 M_{-i}=\Pr(U,-U^{-1}\in M).                              \tag{8}
\]

These probabilities use denominator `q`, not `p`. They are defined for
all odd primes, without excluding exceptional orbits. Put

\[
 H=\Pr\bigl(U,-U,U^{-1},-U^{-1}\in A_p\bigr).
\]

**Theorem 1.** For every odd prime,

\[
 \boxed{\quad H=1-4z+2M_i+2M_{-i}-M_-\ge0.\quad}          \tag{9}
\]

Consequently, with

\[
 \Delta=\max\{|M_- -z^2|,\ |M_i-z^2|,\ |M_{-i}-z^2|\},
\]

one has the unconditional inequality

\[
 \boxed{\quad 5\Delta\ge 4z-1-3z^2=(1-z)(3z-1).\quad}    \tag{10}
\]

The right side is positive for `1/3<z<1`. Thus, for example, if the
Erdős limit holds, then `z -> 1/e` and

\[
 \liminf\Delta\ge {4/e-1-3/e^2\over5}
 =0.013102382995\ldots .                                  \tag{11}
\]

In particular, if the factorial image has a limiting density strictly
between `0` and `2/3`, its missing set cannot have all three displayed
correlations asymptotic to `z^2`. For a concrete **conditional** disproof
criterion, if `Delta<=1/100` for infinitely many primes, the Erdős limit
is false: (11) would rule that out. More quantitatively, on any prime
with `Delta<=1/100` and `|A_p|/q>=1/2`, (10) gives

\[
 {|A_p|\over q}\ge {1+\sqrt{17/20}\over3}
 =0.6406514819\ldots>1-1/e.                                \tag{11a}
\]

Neither hypothesis in (11a), nor the existence of an infinite family with
`Delta<=1/100`, is asserted. The computations in Section 7 do not satisfy
that small-correlation hypothesis. In particular, these observations do not
assert that such independence holds for factorials.

**Proof.** Reflection of sign pairs, exchanging the endpoints `f_0=1`
and `f_q=-1`, gives the original-list identity

\[
 r(a)+r(-a)=r(a^{-1})+r(-a^{-1})\quad(a\ne0).            \tag{12}
\]

For the ordered four-tuple in (12), count the four coordinate positions,
including repeated values on an exceptional orbit. A tuple with exactly
one occupied coordinate is impossible. Let `h_j` be the probability of exactly `j`
occupied coordinates, for `j=0,2,3,4`. The action generated by negation
and inversion is transitive on the four coordinate positions, even if
some positions happen to have the same value. Therefore

\[
 z=h_0+\tfrac12h_2+\tfrac14h_3,\qquad
 M_-=h_0,\qquad M_i+M_{-i}=2h_0+\tfrac12h_2.
\]

The second equality uses the fact that if both members of a sign pair
are missing, (12) forces all four coordinates to be missing. Substituting
these expressions into the right side of (9) gives `h_4=H`. Equation
(10) follows by writing each correlation as `z^2` plus an error and
bounding the errors with weights `2,2,1`.  □

### 2.1 Exact LP certificate and sharpness

The coefficient `1/5` in (10) is sharp for the orbit constraints, not a
numerical guess. Fix `1/3<=z<=3/4` and put

\[
 \delta={4z-1-3z^2\over5},\quad
 h_0=z^2-\delta,\quad h_{2,i}=h_{2,-i}=4\delta,\quad
 h_3=4(z-z^2-3\delta),\quad h_4=0.                        \tag{13}
\]

Here `h_(2,i)` and `h_(2,-i)` are the proportions of four-orbits with two
missing coordinates forming an inverse pair or a negative-inverse pair,
respectively. All numbers in (13) are nonnegative and sum to one. Uniformly
rotate each pattern under negation and inversion. Then

\[
 M_-=z^2-\delta,\qquad M_i=M_{-i}=z^2+\delta,
\]

so equality holds in (10). Conversely, (9) is the dual certificate giving
the lower bound. For example, at `z=3/8`, the exact primal weights are
`h_0=1/8`, `h_(2,i)=h_(2,-i)=1/16`, `h_3=3/4`, `h_4=0`, with
`delta=1/64`.

These are abstract generic-orbit patterns. They can be lifted to
nonnegative integer multiplicities satisfying (2) and mean multiplicity
one: start with `(0,1,0,1)` or `(0,1,1,0)` for the two types of
2-support orbit and `(2,0,1,1)` for a 3-support orbit, with the allowed
rotations. The two 2-support types have equal weights. The initial mean
number of even, respectively odd, half-orbit visits is `h_3+4 delta<=1`;
add visits to already-positive parity components, in equal mean amounts,
to make both means one. Randomizing orientations balances square and
nonsquare odd visits. This is a feasibility statement for the displayed
constraints, not a construction of actual factorials or of Poisson
single-label multiplicities.

## 3. Half-graph degrees do not determine support

Form the actual **half graph** whose vertices are all sign/inverse orbits
and whose physical edges are

\[
 O(f_{i-1})\;--\;O(f_i),\qquad 1\le i\le m.
\]

Retain loops and parallel edges. The ratios `f_i/f_(i-1)=i` in the half
path form one representative of each sign pair. For any two orbit
vertices `O(a),O(b)`, an edge ratio modulo sign is one of

\[
 b/a,\quad a/b,\quad ab,\quad (ab)^{-1}.
\]

Thus there are at most four half-edges between two vertices. For a loop
there are at most three possibilities, `1,a^2,a^(-2)` modulo sign. On a
generic orbit, put

\[
 T_e=x+y,\qquad T_o=z+w.
\]

These are the numbers of even and odd first-half occurrences,
respectively, and the degree of that vertex is exactly

\[
 \deg(O(a))=2(T_e+T_o).                                    \tag{14}
\]

The endpoints `f_0,f_m` are exceptional, so every generic first-half
occurrence contributes degree two.

For nonnegative integers `u,v`, define the minimum and maximum possible
numbers of occupied labels on a generic orbit, given `T_e=u,T_o=v`:

\[
 L(u,v)=\begin{cases}0&u=v=0,\\2&\text{exactly one of }u,v\text{ is positive},\\3&u,v>0,\end{cases}
\]

\[
 U(u,v)=\begin{cases}0&u+v=0,\\2&u+v=1,\\3&(u,v)=(1,1),\\4&\text{otherwise}.\end{cases}                           \tag{15}
\]

To see this, the support of (2) consists of the four sums of one of
`x,y` and one of `z,w`. Concentrating each positive total in one
component gives `L`; splitting a total of at least two into both its
components gives `U`. Both bounds are attained for every `u,v`.

**Theorem 2.** If, along any prime sequence, the empirical joint
orbit-visit law of `(T_e,T_o)` on generic orbits tends to two independent
`Poisson(1)` variables, then

\[
 {3-2/e-e^{-2}\over4}
 \le \liminf {|A_p|\over p}
 \le \limsup {|A_p|\over p}
 \le 1-{9\over4e^2}.                                       \tag{16}
\]

The endpoints are `0.532226458605...` and `0.695495612718...`. The
hypothesized orbit-degree law is **not proved for the factorials**. Even
if proved, it would not determine `1-1/e=0.632120558829...`.

**Proof.** Sum (15) over generic orbits; the exceptional orbits contribute
only `O(1)` labels, and the number of generic orbits is `p/4+O(1)`. The
bounded functions `L,U` can be averaged under the hypothesized
probability-law convergence. If `X,Y` are independent `Poisson(1)`, then

\[
 \mathbb E L(X,Y)=3-2/e-e^{-2},\qquad
 \mathbb E U(X,Y)=4-9e^{-2}.
\]

For the second formula, the cases `(0,0)`, `X+Y=1`, and `(1,1)` have
probabilities `e^-2`, `2e^-2`, and `e^-2`, respectively. Divide by four.
□

### 3.1 Both endpoints are realizable with exact quadratic projection

The interval (16) is sharp even under more than the abstract rectangle
constraints. Along `p = 7 (mod 8)`, there are two sequences of synthetic
words `x_0,...,x_q` with all of the following properties:

* `x_0=x_1=1`, `x_m=f_m`, `x_q=-1`, and
  `x_n x_(q-n)=(-1)^(n+1)` for every `n`;
* `chi(x_n)=chi(f_n)` **at every index**, so all actual Legendre-projected
  transition and multiplication identities hold pointwise;
* their generic-orbit `(T_e,T_o)` empirical laws tend to independent
  `Poisson(1)` variables;
* their half-orbit graphs have at most four edges between any two vertices
  and at most three loops at a vertex; and
* the two support limits are the lower and upper endpoints of (16).

In fact these examples can be made to have `x_0=x_1=x_2=1`, so their
first two adjacent multipliers coincide. They do **not** have the actual
multiplier permutation or the actual numeric recurrence. The statement
about multiplication identities is only after applying `chi`.

**Construction and proof.** Here `m=2N+1`, `N=(p-3)/4`, and there are
exactly `N` generic four-orbits. Each has two squares `a,a^(-1)` and two
nonsquares. Set the three first-half anchors `x_0=x_1=1`, `x_m=f_m`.
There are `N` free even positions and `N-1` free odd positions before
`m`.

Independently throw `N` even and `N-1` odd balls uniformly into the `N`
generic orbits. With probability tending to one, their joint empirical
occupancy tends to two independent `Poisson(1)` laws, the largest load is
`O(log^2 N)`, and the number of empty orbits is `(e^-2+o(1))N`. This is
the usual multinomial factorial-moment calculation, or follows from a
second-moment calculation on orbit indicators.

For the lower endpoint concentrate each positive even load in either
`x` or `y`, and each positive odd load in either `z` or `w`. For the
upper endpoint split each load of size at least two between its two
components; a size-one load is put in either component. In both cases
choose component orientations independently and fairly. The support of
each orbit is then its `L` or `U` value. By (7), among the actual free
odd positions the number with `chi(f_n)=1` is `(N-1)/2+o(N)`. The total
chosen `z` load has the same asymptotic, with high probability. Move
`o(N)` individual odd balls between `z` and `w` to make these two totals
exactly equal. This does not change any `(T_e,T_o)` and changes total
support by `o(N)`.

Now assign odd positions of the correct sign to their `z` or `w`
demands. Assign the even positions to their `x` or `y` demands in any
order: the even pair `{a,-a^(-1)}` (and similarly the other even pair)
contains one square and one nonsquare, so it has a unique value with the
prescribed `chi(f_n)`. Complete the word by Wilson reflection. Equation
(1) then ensures the prescribed Legendre symbol also at the reflected
positions. The fixed midpoint has the correct sign because it is the
actual `f_m=+/-1`.

It remains to justify the graph caps. Randomly permute the orbit demands
among even positions and separately among the square and nonsquare odd
positions. Each of these groups has size `>=cN` for some fixed `c>0`,
and each orbit has at most `L=O(log^2 N)` demands in a group. The expected
number of nonforced loops is `O(L)`. For two disjoint path edges, the
probability that they have the same unordered orbit endpoints is
`O((L/N)^2)`; for two edges sharing a time position it is `O(L/N)`.
There are `O(N^2)` and `O(N)` such pairs, respectively, with only `O(1)`
endpoint exceptions. Hence the expected number of pairs of parallel
edges is `O(L^2)`. Choose a realization with `o(N)` offending edges.

Mark the free endpoints of all these offending edges and of all
nonforced loops. Replace each marked position by a label in a distinct,
initially empty generic orbit, with its prescribed Legendre symbol; then
reflect it. There are enough empty orbits. Unchanged edges are simple
except for the forced loop at `x_0=x_1`, and every new orbit occurs only
once in the first half, so it has degree at most two. The edits change
only `o(N)` orbit degrees and labels. Finally set `x_2=1` and reflect it;
`chi(2)=1` on `p = 7 (mod 8)`. The exceptional vertex then has only the
two forced loops at edges 1 and 2 and at most two other incident
half-edges. Thus the stated caps still hold, while multipliers 1 and 2
are both 1. The support limits are the expectations in the proof of
Theorem 2.  □

## 4. Actual duplication identities on fixed congruence families

The following result uses the actual factorial values, not a model.
Wilson and the finite duplication identity give

\[
 f_n f_{m+n}=f_m\,4^{-n}f_{2n}\qquad(0\le n\le m).        \tag{17}
\]

To prove it, use `m+j=(2j-1)/2` in `F_p` and separate even and odd
factors in `(2n)!`.

**Theorem 3.** Fix `d>=2`. Along primes `p = 1 (mod 4d)`, let `chi_d`
be any multiplicative character of exact order `d`. For `n` uniformly
chosen from `d,2d,...,m`, set

\[
 X=\chi_d(f_n),\quad Y=\chi_d(f_{m+n}),\quad Z=\chi_d(f_{2n}).
\]

Then `Z=XY` identically, while each of the three pairs `(X,Y)`, `(X,Z)`,
`(Y,Z)` tends to the uniform law on `mu_d^2`. The total-variation distance
from three independent uniform `mu_d` variables tends to `1-1/d`.
For `d=4` on the fixed family `p = 1 (mod 16)`, the same assertions hold
with `n` uniform on **all** of `1,...,m`.

**Proof.** In this family `m` is even and `f_m^2=-1`. Because `4d|q`,
every element of order four is a `d`th power, so `chi_d(f_m)=1`. If
`d|n`, then `chi_d(4^n)=1`, and (17) proves `Z=XY`.

For pairwise uniformity it suffices, by character orthogonality, to show
that for `0<=r,s<d`, not both zero,

\[
 \sum_{1\le k\le m/d}
 \chi_d(f_{dk})^r\chi_d(f_{m+dk})^s \ll_d p^{7/8}.       \tag{18}
\]

Use the same shift/Cauchy proof as in (7), shifting `k` by `j` and thus
both factorial indices by `dj`. For an off-diagonal pair of shifts, the
two sets of linear factors have roots in short intervals separated by
`m`; for `dK<m` they are disjoint modulo `p`. At least one block has a
nontrivial character exponent, so the resulting Kummer function is not
a `d`th power. The complete Weil bound is
`O_d((j-k)sqrt(p))`, with `O_d(K)` common-zero exceptions. The same
choice `K=floor(p^(1/4))` proves (18). Thus `(X,Y)` is uniform up to
`o(1)` in each of its `d^2` cells, and `Z=XY` makes either other pair
uniform as well. The surface `z=xy` has `d^2` of the `d^3` cells, giving
the total-variation limit.

For `d=4` and `p=1 (mod 16)`, quadratic reciprocity gives
`chi_4(4)=chi_2(2)=1`; also `chi_4(f_m)=1`. Thus (17) gives `Z=XY` for
all `n`. The same argument with unit shifts instead of `d`-shifts proves
the pairwise uniformity. Dirichlet supplies infinitely many primes in
each fixed congruence class.  □

For comparison, when `p=3 (mod 4)` the quadratic triple satisfies
`XY=chi(f_m)Z` for all `n`, with pairwise uniformity by the same
character-sum proof; `chi(f_m)=+/-1` may depend on `p`. These exact
multivariate dependencies do not imply a deviation of `|A_p|`.

## 5. An explicit small-support word with multiplier permutation

This construction is self-contained and works on the fixed Dirichlet
family `p = 3 (mod 4)`; in particular it works on `p = 7 (mod 8)`.
It shows why the numeric order and Costas restrictions in the actual
recurrence matter.

**Theorem 4.** Let `p = 3 (mod 4)` and `q=2m`. There is a synthetic
word `x_0,...,x_q in F_p^*` such that

\[
 x_0=x_1=1,\quad x_m=f_m,\quad x_q=-1,\quad
 x_nx_{q-n}=(-1)^{n+1},                                   \tag{19}
\]

all `q` adjacent multipliers `x_i/x_(i-1)` are distinct, and

\[
 \chi(x_n)=\chi(f_n)\quad(0\le n\le q),\qquad
 |\{x_1,\ldots,x_q\}|\le4\sqrt{p-3}+4.                    \tag{20}
\]

For all sufficiently large such primes the construction can be chosen
to violate lag-one Costas and at least one of the true factorial gap
bounds `c_2<=2`, `c_4<=4`.

**Proof.** For `p=3`, take `x_n=f_n`; all assertions are immediate.
Assume `p>=7`. Let `h=(m-1)/2=(p-3)/4`, `B=ceil(sqrt(h))`, and work
additively in `Z/mZ`. Put

\[
 T=\{0,1,\ldots,B-1\}\cup\{-jB:0\le j\le\lfloor h/B\rfloor\}.
\]

For every `1<=k<=h`, write `k=jB+b`, `0<=b<B`, and join `-jB` to `b`.
The edge has difference `k`. These edges form a connected graph: each
`b>0` is joined to 0 by `k=b`, and each `-jB` is joined to 0 by
`k=jB`. The two parts of `T` meet only at 0. Replace each edge by both
directions. The resulting directed graph is Eulerian; a circuit starting
at 0 has successive differences exactly the nonzero elements of
`Z/mZ`, each once. Prepend a zero increment. We obtain a permutation
`u_1,...,u_m` of `Z/mZ` with `u_1=0` and all partial sums
`U_n=sum_(i<=n)u_i` in `T`.

Let `g` generate `F_p^*`, let `h_0=g^2`, and interpret each Legendre
symbol as the field element `+1` or `-1`. Set

\[
 w_i=\chi(i)h_0^{u_i}\quad(1\le i\le m),\qquad
 w_{q+1-i}=-w_i,\qquad x_0=1,\quad x_n=\prod_{i=1}^n w_i.  \tag{21}
\]

The first `m` multipliers use exactly one element from each sign pair,
because the powers of `h_0` run through all squares; their reflected
multipliers supply the other element. Thus the full multiplier word is a
permutation and `w_1=1`. Its half-orbit graph also obeys the same
four-edge and three-loop caps as in Section 3. Since `chi(-1)=-1`, both
the first and second halves satisfy `chi(w_i)=chi(i)`. Hence `chi(x_n)=chi(f_n)` for every
`n`. The total product is `-1`, and reflected multipliers give (19).
At the midpoint both `x_m` and `f_m` are in `{+1,-1}`; their Legendre
symbols agree, so `x_m=f_m`.

For `n<=m`, the value `x_n` lies in `+/- h_0^T`; its reflection lies in
`+/- h_0^(-T)`. Therefore

\[
 |\{x_1,\ldots,x_q\}|\le4|T|
 \le4\bigl(B+\lfloor h/B\rfloor\bigr)
 \le4\sqrt{p-3}+4.
\]

For the asserted failures, take `B>=11`. First traverse all two-edge
star excursions `0 -> b -> 0`, `1<=b<B`, before the remaining Euler
circuit. This is possible: after removing the stars, every `b` is joined
to `-B` by the edge `k=B+b`, and each `-jB` is joined to 0 by `k=jB`;
for `B>=11`, all these edges exist. Order the first six stars as
`1,6,2,5,3,4`. Then

\[
 u_4-u_3=u_8-u_7=u_{12}-u_{11}=7\pmod m.
\]

The three corresponding multiplier ratios have the same square part and
only two possible signs, so two are equal. Actual factorial multipliers
have all ratios `(i+1)/i` distinct, so lag-one Costas fails.

Also, after each star excursion the partial exponent is 0. Thus
`x_1,x_3,...,x_(2B-1)` all lie in `{+1,-1}`. Among every three
consecutive members of this subsequence at least two agree. If `c_d(x)`
counts equal word entries at gap `d` in indices `1,...,q`, summing over
these triples yields

\[
 B-2\le2c_2(x)+c_4(x).
\]

For `B>=11` this contradicts the simultaneous inequalities
`c_2(x)<=2`, `c_4(x)<=4`.  □

The true bounds used in the last paragraph follow directly from

\[
 {f_{n+d}\over f_n}=\prod_{j=1}^d(n+j),\qquad
 c_d(f)\le d,                                             \tag{22}
\]

because the degree-`d` polynomial on the right minus 1 is nonzero. More
strongly, the actual multipliers satisfy for **every** lag `d`

\[
 {f_{i+d}/f_{i+d-1}\over f_i/f_{i-1}}
 ={i+d\over i}=1+{d\over i},                               \tag{23}
\]

which is injective in `1<=i<=q-d`. These are not consequences of (19),
(20), and multiplier permutation. In particular, (20) is not a bound
on `|A_p|`. Pointwise Legendre agreement preserves (17) only **after**
applying `chi`; it does not assert the field-valued identity for `x`.

## 6. A Poisson-compatible word with the same exact quadratic data

There is also no contradiction in the opposite direction: the exact
reflection, pointwise Legendre word, and multiplier permutation of
Theorem 4 are compatible with the conjectured one-label law.

**Theorem 5.** For `p=3 (mod 4)`, choose `u_1=0` and choose
`u_2,...,u_m` uniformly among permutations of the nonzero elements of
`Z/mZ`. Define `w_i,x_n` by (21). As `p -> infinity` through this fixed
prime family:

* all the exact properties in (19), pointwise Legendre agreement, and
  distinctness of all adjacent multipliers hold;
* on a generic sign/inverse orbit, the four parity components
  `(x,y,z,w)` of its multiplicity rectangle converge jointly to four
  independent `Poisson(1/2)` variables, uniformly in the orbit;
* the empirical proportion of labels of multiplicity `k` converges in
  probability to `e^-1/k!` for each fixed `k`, and the image density
  converges in probability to `1-1/e`; but
* the probability of lag-one Costas is `exp(-Omega(p))`.

Here `(x,y,z,w)` denotes the parity counts of the **synthetic word**;
it is not a statement about factorial multiplicities.

**Proof.** The exact assertions are the same as in Theorem 4. Write
`S_n=u_1+...+u_n` and `s_n=chi(f_n)`. In the first half,
`x_n=s_n h_0^{S_n}`. We first record a mixing estimate. For fixed `r`,
if indices `n_1<...<n_r` have all intervening blocks and the unused tail
of length at least `L=C_r log m`, then `(S_(n_1),...,S_(n_r))` is jointly
uniform on `(Z/mZ)^r` with relative pointwise error `o(1)`, uniformly in
the requested values.

Indeed, in any nontrivial Fourier coefficient, some intervening block
has a nontrivial character `eta`. Pair `L` of its positions with `L`
positions in the unused tail and average independent swaps. For
independent uniform `A,B` in `Z/mZ \ {0}`,

\[
 \mathbb E\left|{1+\eta(A-B)\over2}\right|
 \le\sqrt{\frac{1+(m-1)^{-2}}2}\le\frac34
\]

for large `m`. Conditioning the `2L` draws to be distinct costs at most
a factor two. Thus each nontrivial joint Fourier coefficient is at most
`2(3/4)^L`; Fourier inversion gives the relative error after choosing
`C_r` large enough.

For the required factorial moments, first restrict to first-half anchors
`n<=alpha m`, with fixed `alpha<1`, retaining both `n` and its reflection
for each selected anchor. For a generic orbit choose its square
representative `a=h_0^t`, with `t!=0`. At each even index, the event for
either even component specifies one of `S_n=t,-t`, depending on
`s_n`. At an odd index with `s_n=1`, the `z` event is
`S_n in {t,-t}`; with `s_n=-1`, the analogous event is the `w` event.
By (7), the two odd signs each occur `alpha m/4+o(m)` times, and there
are `alpha m/2+O(1)` even indices. The mixing estimate therefore gives
all mixed falling-factorial moments of the four truncated counts as
`(alpha/2)^(total order)`.

The tuples of indices with a gap below `L` contribute `o(1)`: their
number is `O_r(L m^(r-1))`, and successively exposing the last increment
in each block bounds their joint event probability by
`(2/((1-alpha)m))^r`. For the discarded tail, a uniform `k`-subset of
`m-1` distinct group elements has any prescribed sum with probability at
most

\[
 \min\{1/(m-k),\ 1/(k+1)\}\le 2/m,
\]

by exposing the last selected element or the last element of its
complement. The deterministic `k=0,m-1` endpoints cannot hit a generic
orbit. Thus the expected number of its tail hits is `O(1-alpha)`,
uniformly in the orbit. First let `m -> infinity` and then
`alpha -> 1`: the four counts converge to independent `Poisson(1/2)`.

The same calculation for any two distinct generic orbits gives eight
independent Poisson limits, uniformly in the pair. Consequently the
variance of each empirical multiplicity proportion tends to zero. Each
individual total is the sum of two independent `Poisson(1/2)` variables,
so it is `Poisson(1)`, proving the empirical and support assertions.
The exceptional labels contribute only `O(1)` to the support.

Finally, select `K=floor(m/16)` disjoint adjacent pairs of first-half
multiplier positions for which the prescribed Legendre symbol of the
ratio is the same; such a selection exists by pigeonhole. Reveal their
square exponents successively. If `j-1` previous exponent differences
are distinct, each forbids at least `m/2` of the at most `m^2` next
ordered pairs, for large `m`. The forbidden classes are disjoint.
Thus the conditional probability of a repeated ratio is at least
`(j-1)/(2m)`, and

\[
 \Pr(\text{lag-one Costas})
 \le\prod_{j=1}^K\left(1-{j-1\over2m}\right)
 \le\exp\!\left(-{K(K-1)\over4m}\right).
\]

This is exponentially small in `p`.  □

In this model the limiting missing correlations are

\[
 z=e^{-1},\qquad M_-=e^{-2},\qquad M_i=M_{-i}=e^{-3/2},
\]

which satisfy Theorem 1. This is a proof about the synthetic model, not
about the actual factorial correlations.

## 7. Computations and the remaining arithmetic gap

`Submission/check_orbit_obstruction_new478.py` checks (1)--(2), (9),
(14), the edge caps, the explicit Euler construction, the projected
multiplication identities, and the two graph-capped degree constructions.
It solves the finite orbit LP with SciPy and checks its rational
certificate; e.g. it returns `delta=13/2000, 1/64, 1/20` at
`z=7/20, 3/8, 1/2`. It also checks the actual graph and Euler model for
all primes `p = 3 (mod 4)` up to 500. A sample of its actual-factorial
output is:

| `p` | `|A_p|/p` | `z` | `M_-` | `M_i` | `M_-i` | `H` |
|---:|---:|---:|---:|---:|---:|---:|
| 10007 | 0.634356 | 0.365581 | 0.133120 | 0.221067 | 0.220668 | 0.288027 |
| 100003 | 0.632411 | 0.367583 | 0.135797 | 0.222296 | 0.224016 | 0.286494 |
| 1000003 | 0.632281 | 0.367718 | 0.134960 | 0.222708 | 0.223366 | 0.286313 |

For the synthetic construction of Theorem 4, at `p=10007` the support
is 398, below the proved bound 400, and `c_2=2514`, `c_4=2396`;
its **field-valued** duplication identity fails at 5002 indices. At
`p=100103`, one seeded finite construction of Section 3.1 gives
support ratios 0.532382 and 0.695614 for the two endpoints. These are
finite checks, not proofs of limits. The limits in the theorems were
proved independently above.

A separate direct CP-SAT experiment is reproducible with
`Submission/check_orbit_sat_new478.py 31`. For `p=19,23,31`, it minimizes
and maximizes support under exact Wilson reflection, the true Legendre
word, a multiplier permutation with `w_1=1,w_2=2`, all modular Costas
lags, all gap bounds (22), and the **field-valued** duplication identity
with the actual midpoint. Both optimizations return `OPTIMAL` and support
sizes 11, 16, 20, respectively; each returned witness is independently
checked by the script. For `p=47`, a 30-second run returned `UNKNOWN`,
not infeasibility or an optimality certificate. These are only finite
computer-assisted statements; they establish no infinite-prime result.

The unproved issue is precisely the arithmetic interaction discarded by
the synthetic constructions: the actual ordered multipliers are
`1,2,...,q`, so (22), all the Sidon/Costas constraints (23), and the
field-valued multiplication identities hold **simultaneously**. Neither
(9), the coarse degree law, nor fixed-character cancellation controls the
necessary singleton, long-range occupation statistics under all those
conditions. Proving suitable collective correlations, or a fixed-epsilon
support bound for the actual sequence on an infinite prime family, remains
open in this investigation.

### References and verification inputs

* M. Garaev, F. Luca, I. Shparlinski, *Character sums and congruences with
  n!*, arXiv:math/0403422, for the factorial character-sum method.
* O. Klurman and M. Munsch, *Distribution of factorials modulo p*,
  arXiv:1505.01198, for the status and background of the support problem.
* A. Grebennikov, A. Sagdeev, A. Semchankau and A. Vasilevskii,
  *On the sequence n! mod p*, arXiv:2204.01153, for known sublinear image
  bounds and context.
* Standard Dirichlet and Weil theorems, used only in the explicitly
  indicated places. The LP, graph, and Euler arguments are proved above.
