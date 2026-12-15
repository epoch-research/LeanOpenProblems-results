# Heavy-cycle resolution: arbitrary cores and sharper global refactorization

This is a companion to `HeavyResolution184Research.md`, not a replacement for
it. All graphs are finite and simple, all cycles are actual **simple** cycles,
and every reciprocal degree in a cycle is taken in the original graph `G`.
The universal fixed-small-`c` question remains **open in this investigation**:
I do not prove `p_c(G)=O(n)` for all even graphs for any fixed `c<1`, do not
exhibit a superlinear unrestricted fractional deficit for any such `c`, and
do not prove universal `O(n)` additive integral rounding. The unrestricted
quadratic counterexample at `c=1`, the signed cut inequality, and the exact
fractional Cartesian-product/group results are in the companion. The examples
here do not use a fixed-support deficit as a lower bound. No claim of
literature-wide novelty is made, and `Submission/Spec.lean` was not altered.

The additional conclusions are:

* **Arbitrary core, exact fractional coverage.** If `H` is *any* graph on
  `k>=2` vertices and `a>=3k`, then `G=I_a join H` has `p_{1/2}(G)=0`.
  The proof explicitly covers the edges of `H` as well as all cross edges,
  and yields an exact signed-dual comparison with arbitrary negative entries.
  It is not limited to a clique or transitive core. The later companion
  `HeavyResolution184ResearchJoin.md` improves this to `a>=k-1`, except for
  a two-edge tree, with a different support and an explicit overlap caveat.
* **Overlapping cells and a real rounding construction.** The same cycles
  transfer across arbitrary edge-disjoint overlapping cells, with a precise
  original-degree bound. If at most `k_i/4` vertices of the independent side
  of each cell have any outside incidence, then the cells are exactly
  fractionally covered at threshold `1/4`. If in addition
  `a_i>=max{3k_i,k_i^2}`, a new integral packing at threshold `1/2` leaves
  at most `2n+|E_0|` edges. A `k`-connected even family has
  `n=Theta(k^2)`, `|E|=I=Theta(k^3)`, zero fractional `1/2` deficit and an
  integral `1`-heavy remainder of only `(n-k)/3`.
* **A uniform half-heavy near-linear rounding for odd primes.** If `G` is a
  Cayley graph on `F_p^d`, `p` odd, with `m` antipodal generator pairs and
  `t=max(1,ceil(log_p m))`, then an unrestricted `1/2`-heavy integral packing
  leaves at most `(m mod t)n <= (t-1)n` edges. It covers **all** edges if
  every `t`-dimensional subspace contains at most `m-(m mod t)` of the
  representatives. This hypothesis holds in particular when `t` divides `m`
  or the representatives have rank at least `t+(m mod t)`. In the whole
  family, the companion proves `p_1(G)=0`; hence this is a genuine global
  refactorization of a zero-deficit fractional instance, although the
  general bound is `O(n log_p m)`, not `O(n)` uniformly in all parameters.
  When `m<=p^2`, a standard order-`p^2` Hamilton-decomposition theorem
  removes the remaining flat exception and gives a full `1/2`-heavy integral
  partition.
* **Sharper full group partitions.** Every odd-prime graph as above has
  a full integral original-`p^2/(p^3+1)`-heavy partition; for `p=3` the
  threshold is `9/28`. Every even-degree binary Cayley graph has a full
  original-`8/65`-heavy integral partition. For odd binary degree,
  `p^{int}_{4/33}=n/2`, exactly. The prime-dependent threshold tends to zero
  as `p` grows, and none of these special-class results resolves the
  universal graph question.

The exact verifier `HeavyResolution184ResearchExtensionVerify.py` constructs
and checks actual cycles and rational loads. It is a falsification aid, not a
substitute for the proofs below.

## 1. The LP and a useful exact comparison

For `D_v=d_G(v)` and `c>0`, write

\[
 W_G(C)=\sum_{v\in C}D_v^{-1},\qquad
 p_c(G)=\min\Bigl\{\sum_e z_e:\ \sum_{C\ni e}x_C+z_e=1,\
             \quad x_C,z_e\ge0,\ W_G(C)\ge c\text{ if }x_C>0\Bigr\}.
\]
The signed dual is
\[
 p_c(G)=\max\Bigl\{\sum_e y_e:\ y_e\le1,\quad y(C)\le0\text{ for all
 original-}c\text{-heavy simple cycles}\Bigr\},                  \tag{1}
\]
with **no lower bound** on `y_e`. An exact fractional partition into heavy
cycles gives the stronger inequality `sum_e y_e<=0` for every vector
satisfying just the heavy-cycle constraints, independently of all signs.
Write `p_c^int(G)` for the smallest number of edges left by an edge-disjoint
heavy-cycle packing. All displayed remainder bounds concern actual cycles,
not selection from a prescribed LP support.

## 2. Exact fractional coverage with an arbitrary dense core

### Theorem 2.1

Let `H` be any simple graph on `B`, `|B|=k>=2`, and let `A` be an independent
set of size `a>=3k`. In
\[
 G=I_A\mathbin{\mathrm{join}}H,
\]
every `A` vertex has degree `k` and every `v in B` has degree
`a+d_H(v)`. There is an exact fractional edge partition into simple cycles
that each contain at least `ceil(k/2)` vertices of `A`. In particular
\[
 \boxed{p_{1/2}(G)=0.}                                           \tag{2}
\]
No assumption on evenness, regularity, or structure of `H` is needed.

**Proof.** A standard one-factorization of a complete graph gives `k` proper
matchings partitioning `E(K_k)`; if `k` is even, take its `k-1`
one-factors and one empty matching, and if `k` is odd, delete a dummy vertex
from the one-factorization of `K_{k+1}`. Intersect them with `E(H)` to get
matchings `M_1,...,M_k` partitioning `E(H)`.

For one matching `M`, regard each matched pair and each unmatched vertex as a
block. There are `t=k-|M|>=ceil(k/2)` blocks. Choose `t` distinct vertices
of `A`, and arrange them cyclically, placing one block between each
consecutive pair. Inside a matched block traverse its edge of `H`; inside a
singleton block use no `H` edge. This is a simple cycle, including the
one-block triangle when `k=2` and `|M|=1`. It contains every core vertex and
`t` independent-side vertices, and has original mass at least `t/k>=1/2`.

For each `M_j` average all such cycles over a uniformly random injection of
its `t` connector vertices into `A`, with total coefficient 1. An `H` edge
has load exactly 1. At a fixed `v in B`, a matching containing `v` uses one
cross edge there and any other matching uses two. Hence the load on each
particular cross edge `uv`, `u in A`, is
\[
 \frac{2k-d_H(v)}a\le\frac{2k}a<1.                            \tag{3}
\]
It remains to fill the nonnegative cross-edge residual
\[
 z_{uv}=\frac{a-2k+d_H(v)}a=\frac{2\lambda_v}a,\qquad
 \lambda_v=\frac{a-2k+d_H(v)}2.                                \tag{4}
\]
Put `L=a-2k`, `Delta=max_v d_H(v)`, `h=|E(H)|`,
`lambda_*=max_v lambda_v=(L+Delta)/2`, and
`t_0=max(2,ceil(k/2))`. Since `L>=k>=Delta` and `2h>=2Delta`,
\[
 \begin{aligned}
 2\Bigl(\sum_v\lambda_v-t_0\lambda_*\Bigr)
 &= (k-t_0)L+2h-t_0\Delta\\
 &\ge (k-2t_0+2)\Delta\ge0.                                  \tag{5}
 \end{aligned}
\]
This includes `k=2`, where the last factor is zero.

The vector `(lambda_v/lambda_*)_{v in B}` belongs to the polytope
\[
 \{x\in[0,1]^k:\sum_vx_v\ge t_0\},
\]
whose vertices are the 0--1 indicators of subsets of size at least `t_0`.
For completeness, if a point has two fractional coordinates, move them in
opposite directions when the sum constraint is tight; if the sum constraint
is slack, move one fractional coordinate. A point with exactly one
fractional coordinate cannot be tight because `t_0` is an integer. Thus no
fractional point is a vertex. Express the vector as a convex combination of
subsets `S` with `|S|>=t_0`.

For each `S`, choose `|S|` vertices of `A` uniformly and average Hamilton
cycles of the complete bipartite graph on these two equally sized sets.
There is such a simple cycle since `|S|>=2`. In that average, for each
`v in S` and `u in A`, the probability of using `uv` is exactly `2/a`.
Give this average total coefficient `lambda_*` times the probability of
`S`. By the subset marginals its load on `uv` is exactly `2lambda_v/a`,
as required by (4). Every such cycle has at least `t_0>=k/2` vertices of
original degree `k`, hence is `1/2`-heavy. Together with the matching cycles,
all `H` and cross edges have load exactly 1. ∎

The verifier uses an explicit rational realization of the subset
combination, rather than a numerical LP: lay intervals of lengths
`lambda_v/lambda_*` consecutively on a line and select the intervals met by
`u+Z` for a uniform `u in [0,1)`. Each marginal is correct, and the selected
subset size is the floor or ceiling of the sum, hence at least `t_0`.

### 2.1. Arbitrarily overlapping joins

Partition `E(G)` into exceptional edges `E_0` and edge-disjoint cells
\[
 F_i=I_{A_i}\mathbin{\mathrm{join}}H_i,
 \quad |A_i|=a_i\ge3k_i,\quad |V(H_i)|=k_i\ge2.
\]
Vertices may be shared among arbitrarily many cells; all vertices displayed
in a cell are incident with cell edges. Let `s_i=ceil(k_i/2)` and let
\[
 \omega_i=\min_{\substack{S\subseteq A_i\\ |S|=s_i}}
                  \sum_{v\in S}\frac1{d_G(v)}.                 \tag{6}
\]
The exact cell partition in Theorem 2.1 uses at least `s_i` vertices of
`A_i` in each cycle, so it is original-`omega_i`-heavy even after arbitrary
vertex overlap. Therefore
\[
 \boxed{p_c(G)\le |E_0|+\sum_{\omega_i<c}|E(F_i)|.}            \tag{7}
\]
The bad-cell sum is an **upper** bound, not a lower bound: global cycles
mixing cells remain allowed.

In particular, suppose at most `q_i<=k_i/4` vertices of `A_i` have any edge
of `G` outside `F_i`. All other `A_i` vertices have original degree exactly
`k_i`, and each support cycle contains at least
`ceil(k_i/2)-q_i>=k_i/4` of them. Thus
\[
 \boxed{p_{1/4}(G)\le |E_0|.}                                  \tag{8}
\]
This is a direct simultaneous comparison of signed edge sums, with no
restriction on negative values or on overlap through the core vertices. If
`q_i=0` in every cell, the same proof gives `p_{1/2}(G)<=|E_0|`.

### 2.2. An integral simultaneous packing with arbitrary cores

Assume in addition that `a_i>=k_i^2` for every cell. Then
\[
 \boxed{p^{\rm int}_{1/2}(G)\le |E_0|+2n.}                    \tag{9}
\]

**Proof.** In each cell discard the `H_i` edges and at most one vertex from
each side to make `a_i,k_i` even. Put
`a'=2 floor(a_i/2)` and `k'=2 floor(k_i/2)`. Since `a_i>=3k_i`,
`2<=k'<=a'`. The complete bipartite graph `K_{k',a'}` has a partition into
`a'/2` cycles of length `2k'`: label the smaller side
`b_0,...,b_{k'-1}` and the larger `a_0,...,a_{a'-1}` and use
\[
 (b_0,a_{2j},b_1,a_{2j+1},\ldots,b_{k'-1},a_{2j+k'-1}),
 \qquad 0\le j<a'/2,                                          \tag{10}
\]
with large-side indices modulo `a'`. For a fixed `b_l` its two neighbors
run through opposite parity classes as `j` varies, including at `l=0`
because `k'` is even. Thus (10) partitions every retained cross edge.

Each cycle contains `k'` vertices of `A_i`, at least `k'-q_i` of which
have original degree `k_i`. If `k_i` is even this is at least `3k_i/4`;
if it is odd and at least 5, it is at least `3k_i/4-1>=k_i/2`;
`k_i=3` and `k_i=2` are immediate since then `q_i=0`. Thus the cycles are
original-`1/2`-heavy. They are edge-disjoint across cells.

The cell remainder is at most
\[
 |E(H_i)|+a_i+k_i\le a_i/2+a_i+a_i/3=11a_i/6.               \tag{11}
\]
At least `a_i-q_i>=11a_i/12` vertices of `A_i` are private. Private sets
from different cells are disjoint: any common vertex has an incident edge
in the other nonempty cell. Consequently `sum_i a_i<=12n/11`. Summing (11)
and adding `E_0` proves (9). ∎

More generally the same proof gives a linear remainder whenever
`sum_i |E(H_i)|=O(n)`; the stronger `a_i>=k_i^2` is just an easy local
sufficient condition. This is an actual packing with arbitrary cycles
allowed; no claim of optimality is made.

### 2.3. Dense high-overlap, high-connectivity example

Take even `k>=4` and `h=k/2-1`. Walecki's construction partitions
`K_k-M` into `h` edge-disjoint Hamilton cycles `H_1,...,H_h`, where `M` is a
perfect matching. Use the same `k` core vertices in every cell, and attach
`a=3k` new private independent vertices to the whole core for each cell.
The resulting graph is even, `k`-vertex-connected, and has
\[
 n=k+3kh,\qquad |E(G)|=hk(3k+1),\qquad
 I=k(h-1)(3k+2).                                                \tag{12}
\]
Here `I=sum_v(d_G(v)-max_i d_{F_i}(v))`; both `|E(G)|` and `I` are
`Theta(k^3)`, while `n=Theta(k^2)`. By (8) with `q_i=0`,
`p_{1/2}(G)=0`. The cycles (10), with `k'=k,a'=3k`, cover every cross edge
and have original mass at least 1 from their `k` private vertices. Leaving
the `hk=(n-k)/3` core edges gives
\[
 \boxed{p_1^{\rm int}(G)\le(n-k)/3.}                            \tag{13}
\]
No fixed-cell restriction is imposed on the optimum. The finite verifier
checks `k=4,6,8`, including exact loads, original weights, and connectivity.

## 3. A matroid grouping lemma for odd prime generators

We use the standard matroid-union criterion: a set can be partitioned
among matroids with rank functions `r_i` if and only if every subset `X`
satisfies `|X|<=sum_i r_i(X)`. See, e.g.,
`/corpus/src/1302.3811/1302.3811.tex:47-55`. We also use the classical
Hamilton decomposability of Cartesian products of cycles, stated in
`/corpus/src/1905.10114/1905.10114.tex:107-111`.

Let `p` be odd, let `S` consist of `m` distinct representatives of antipodal
pairs of nonzero vectors in `F_p^d`, and let `t>=2` satisfy
`m>p^{t-1}`. Write
\[
 m=kt+r,\quad k=\lfloor m/t\rfloor,\quad 0\le r<t.              \tag{14}
\]
Then `k>=r`, and for every rank-`s` subset `X`, `1<=s<t`,
\[
 |X|\le\frac{p^s-1}{2}\le ks.                                  \tag{15}
\]
Indeed `3^{t-1}>=t(t-1)` gives `k>=t-1>=r`. The function
`(p^s-1)/s` is increasing. If `t=2`, then
`k>=floor((p+1)/2)>=(p-1)/2`. If `t>=3`,
`3^{t-1}>=4(t-1)`, so
\[
 m(t-2)>4(t-1)(t-2)\ge2(t-1)^2.
\]
It follows that
`k>=(m-t+1)/t>=m/[2(t-1)]`, which is greater than
`(p^{t-1}-1)/[2(t-1)]`.

Consequences of matroid union:

1. Delete **any** `r` representatives. The remaining `kt` can be
   partitioned into `k` independent `t`-sets. For ranks `<t` use (15),
   and for ranks `>=t` the total truncated rank is `kt`.
2. If every `t`-dimensional subspace contains at most `m-r` members of
   `S`, then all `m` representatives can be partitioned into `k-r`
   independent `t`-sets and `r` independent `(t+1)`-sets. For rank `<t`
   use (15), for rank `t` use the stated flat bound, and for rank at least
   `t+1` the total truncated rank is the full capacity `m`.

The second flat condition is automatic when `r=0`, or when
`rank(S)>=t+r`: a `t`-flat then omits at least `r` representatives. It is a
real condition, not a consequence of (15): for `p=5,m=11,t=2`, eleven
representatives in one 2-flat violate it. Their five rank-2 truncations have
total rank only 10. This shows failure of this **particular independent-group
partition**, not any unrestricted heavy-packing lower bound.

An independent `s`-set induces disjoint cosets of `C_p^s`. Its Hamilton
decomposition uses each generator-class edge exactly once. Since the
original graph has degree `2m`, every such Hamilton cycle has original mass
`p^s/(2m)`.

## 4. Uniform half-heavy global refactorization, with a quantified remainder

Set `t=max(1,ceil(log_p m))`. If `t=1`, each generator's own `p`-cycle
factors are already `1/2`-heavy. If `t>=2`, (14)--(15) apply and the
`k` independent `t`-groups from item 1 each give cycles of original mass
`p^t/(2m)>=1/2`. Each of the `r` omitted antipodal generator classes has
exactly `n=p^d` edges. Thus
\[
 \boxed{p^{\rm int}_{1/2}(G)\le (m\bmod t)n\le(t-1)n.}         \tag{16}
\]
Under the rank-`t` flat condition in item 2, use all groups and get
\[
 \boxed{p^{\rm int}_{1/2}(G)=0.}                                \tag{17}
\]
For `t=1`, interpret the modulus as zero and (17) as already proved. This
packing is rebuilt from generator edge classes, not rounded by selecting
cycles in an input support. Since the companion establishes `p_1(G)=0`,
(16) is an unrestricted integral refactorization of a zero-deficit
fractional solution. Its `log_p m` factor is unbounded in general, so it
is not a universal `O(n)`-additive rounding theorem.

**Order-`p^2` corollary.** If `m<=p^2`, then (17) holds without the flat
hypothesis. For `t=2`, either `m` is even or `rank(S)>=3`, and the flat
hypothesis holds; the remaining case has rank exactly 2. Every component
then has order `p^2` and is connected and vertex-transitive. The standard
Hamilton-decomposition theorem for connected vertex-transitive graphs of
order `p^2` is quoted in `/corpus/src/1408.5211/1408.5211.tex:52`.
Its Hamilton cycles have original mass `p^2/(2m)>=1/2`, giving the missing
case. This invocation is a published graph theorem, not a finite-computation
claim or an assumed general abelian Hamilton-decomposition conjecture.

## 5. Full integral partitions at an improved prime-dependent threshold

For every odd prime put
\[
 \gamma_p=\frac{p^2}{p^3+1}.
\]
Choose the least positive `t` with
\[
 (p^3+1)p^t\ge 2p^2m.                                          \tag{18}
\]
If `t=1`, individual generator `p`-cycles have mass
`p/(2m)>=gamma_p`. If `t>=2`, minimality gives
\[
 m>\frac{p^t+p^{t-3}}2>p^{t-1}.                                \tag{19}
\]
The last term is interpreted as `1/p` when `t=2`. Therefore the grouping
lemma applies. We show its flat hypothesis is automatic.

A `t`-space contains at most `Q=(p^t-1)/2` representatives. For `t=2`,
(19) gives `m>=Q+1`, and `r<=1`. For `t>=3`, both terms in the numerator
of (19) are odd integers, so
\[
 m-Q\ge\frac{p^{t-3}+3}{2}\ge t-1\ge r.                        \tag{20}
\]
The middle inequality follows from `3^{t-3}>=2t-5`. Hence
`|S intersect U|<=Q<=m-r` for every `t`-flat `U`. Group all generators as
in item 2 of §3 and use their torus Hamilton decompositions. By (18) even a
smallest group gives mass at least `gamma_p`, proving
\[
 \boxed{p^{\rm int}_{\,p^2/(p^3+1)}
       (\operatorname{Cay}(F_p^d,S\cup-S))=0.}                  \tag{21}
\]
This improves the `1/p^2` threshold in the companion to asymptotically
`1/p`; in particular for `p=3` it is `9/28`. It is still not uniform as
`p` tends to infinity.

## 6. Full binary partitions at threshold `8/65`

Let `G=Cay(F_2^d,S)` with even `m=|S|`. For `m<10`, any simple-cycle
partition of the even graph works, since every cycle has original mass at
least `3/m>8/65`; the edgeless case is trivial.

For `m>=10`, choose the largest even `t>=2` satisfying
\[
 2^{t+1}+t/2\le m.                                               \tag{22}
\]
Write `m=kt+2b` with `k=floor(m/t)` and `0<=b< t/2`, and put `a=k-b`.
Here `a>=0`, since (22) implies `k>=t/2`. Apply matroid union with `a`
truncations at rank `t` and `b` at rank `t+2`. For rank `s<=t`, (22) and
`2b<=t-2` give
\[
 kt=m-2b\ge2^t-1,
\]
and `(2^s-1)/s` is increasing. At rank `t+1`, the total truncated rank is
\[
 m-b\ge2^{t+1}+1>2^{t+1}-1;
\]
above that rank it is `m`. Therefore the generators partition into
independent groups of sizes `t` and `t+2`. Their even-dimensional cubes
have Hamilton decompositions, and all output cycles have original mass
at least `2^t/m`.

The next even value fails (22), so
\[
 m<2^{t+3}+(t+2)/2.                                              \tag{23}
\]
If `t=2`, evenness gives `m<=32`, so the ratio is at least `1/8`. If
`t=4`, it gives `m<=130`, so the ratio is at least `8/65`. For `t>=6`,
`(t+2)/2^{t+1}<=1/16`, giving
`2^t/m>16/129>8/65`. Thus
\[
 \boxed{p^{\rm int}_{8/65}(G)=0\quad(m\text{ even}).}            \tag{24}
\]
This strengthens the `1/16` threshold in the companion.

If `m` is odd, remove any one generator perfect matching and apply the same
construction to the even-degree graph with `m-1` generators, but continue to
use original degree `m` for all cycle weights. In the three cases above, the
minimum mass is respectively at least
\[
 4/33,\qquad 16/131>4/33,\qquad 64/517>4/33.
\]
The small cases `m-1<10` are easier, and `m=1` is a matching. The removed
matching has `n/2` edges. Conversely every residual after deleting cycles
has odd degree at every vertex, so it has at least `n/2` edges. Hence
\[
 \boxed{p^{\rm int}_{4/33}(G)=n/2\quad(m\text{ odd}).}           \tag{25}
\]
In particular, for odd `m>=3` this rounds a graph with exact fractional
`p_1=0` to its optimal linear-size integral remainder, after a complete
unrestricted refactorization. It is a special group theorem, not a general
rounding result.

## 7. Checks and remaining gap

From `/workspace/leanproject` run

```text
python3 -B Submission/HeavyResolution184ResearchExtensionVerify.py
sha256sum Submission/Spec.lean
```

The verifier checks the integer capacity inequalities for all even binary
`m=10,...,100000` and six odd primes with `m<=10000`; the binary selector's
smallest displayed ratio is exactly `8/65` at `m=130`. It materializes
binary partitions through `Q_8`, odd-prime partitions through dimensions
4, odd-binary exact matching remainders, half-heavy remainders and both
satisfying and failing flat hypotheses. It exhausts all cores on
`k=2,...,5` plus larger deterministic samples, checking 1,130 arbitrary-core
join partitions cycle by cycle and with exact `Fraction` loads. The shared
family is checked at `k=4,6,8`. The `Q_8`, `C_3^4`, and `C_5^4` templates
are independently constructed as diagonal products of verified lower
Hamilton factors; the verifier checks every edge. A static `C_5^3`
certificate is also checked edge by edge; the verifier imports no optimizer.
Finite tests do not establish the infinite statements.

The unresolved obstruction remains the dense negative-saturated volume in
(5) of the companion: the exact comparisons above apply to special cells or
groups, and no argument forces an arbitrary optimal signed dual to satisfy
the required cut-magnitude charge. The endpoint examples at `c>=1` are
unrestricted counterexamples, but neither they nor the flat-condition
failures answer the fixed-small-`c` fractional question. A universal
`O(n)` integral rounding theorem is likewise not established.
