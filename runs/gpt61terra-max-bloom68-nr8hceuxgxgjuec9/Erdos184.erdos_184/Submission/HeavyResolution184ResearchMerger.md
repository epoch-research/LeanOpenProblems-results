# Heavy-cycle covers, weak optimal duals, and the two-cycle merger barrier

## Scope

This note gives an **unconditional** comparison of optimal signed packing
duals with fractional heavy-cycle covers, and proves such covers have linear
cost for a further class of 2-connected blocks. It also gives a conditional
reduction from a simultaneous two-cycle merger to linear heavy covers.
A proposed one-half or any stronger-than-one-third merger is **false**, even
when one weight is the original reciprocal-degree potential in an even host.
No positive uniform merger constant is proved here. Consequently neither the
universal small-`c` fractional packing question nor general integral
rounding is resolved. A fractional **cover** allows congestion and is not a
packing. All cycles are simple, all `D_v` are original host degrees, and
`Submission/Spec.lean` is unchanged.

The optimizer-free verifier is `HeavyResolution184ResearchMergerVerify.py`.
The unsupported-edge input is Theorem 2.1 of `HeavyDual184Research.md`;
the nonnegative weighted-cycle input is Bondy--Fan as cited there. There is
no claim of literature priority.

## 1. From a cover to an optimal-dual comparison

Let `G` be any finite simple graph, with isolated vertices allowed, and
write `r(G)=|V(G)|-cc(G)`. Define
\[
 \begin{aligned}
 h_c(G)=\min\Bigl\{&\sum_{C\text{ heavy}}x_C+\sum_e s_e:\quad
 x_C,s_e\ge0,\\
 &\sum_{C\ni e}x_C+s_e\ge1\quad(e\in E(G))\Bigr\}.
 \end{aligned}                                                   \tag{1}
\]
Here singleton edges are allowed, and a heavy cycle has
`W_G(C)=sum_{v in C}1/D_v>=c`. This is an ordinary fractional **cover**,
with no upper bound on an edge's load. For a signed heavy-packing dual
`y`, put
\[
 R(y)=\{e:y_e=1\},\qquad
 T_c(y)=\max_{C\text{ heavy}}\sum_{e\in C}(-y_e)_+,
                                                                    \tag{2}
\]
with `T_c(y)=0` if there is no heavy cycle. Every feasible dual obeys
`|R(y) intersect E(C)|<=sum_{e in C}(-y_e)_+` on each heavy cycle.
Consequently, applying any feasible cover in (1) to the marked set `R(y)`
gives the **unconditional** inequality
\[
 \boxed{|R(y)|\le h_c(G)\max\{1,T_c(y)\}.}                     \tag{3}
\]
For an **optimal** dual `y`, complementary slackness with an optimal
fractional packing says that every edge with positive residual has `y_e=1`.
Because each residual is at most 1,
\[
 \boxed{p_c(G)\le |R(y)|\le h_c(G)\max\{1,T_c(y)\}.}          \tag{4}
\]
The first inequality in (4) is not claimed for a nonoptimal dual. The
second term in (3) is the exact cost of the cover, not its packing deficit.
The inequality remains valid with arbitrarily large negative dual entries.

As a concrete sufficient condition on the negative scale, suppose every
nontrivial original component `G_i` has order `n_i` and
`-y_e<=K/n_i` on its negative edges, for a fixed `K`. Any simple cycle has
at most `n_i` edges, so `T_c(y)<=K`. More generally, let
\[
 q_v=\max(\{(-y_e)_+:e\ni v\}\cup\{0\}),\qquad
 S_i=\sum_{v\in G_i}q_v.                                        \tag{5}
\]
Since `(-y_{uv})_+ <= (q_u+q_v)/2`, a cycle in `G_i` has negative mass
at most `S_i`. Thus a bound `h_c(G)=O(n)` together with `max_i S_i=O(1)`
implies `p_c(G)=O(n)` for such an optimum. This permits all `Theta(n^2)`
negative entries of a dense component to be of order `K/n`, so their total
negative magnitude may be `Theta(n)`; the comparison does not assume it is
`O(1)`. It does **not** show that an arbitrary optimum satisfies (5).
Indeed, on the even graph `C_{3k}` put `y=1` on `k` edges and `y=-1/2`
on the other `2k`. For fixed `c` and sufficiently large `k`, the sole
cycle is heavy, the full cycle is a zero-deficit packing, and this dual is
optimal with `T_c(y)=k`. The zero dual is another optimum with `T_c=0`.
Thus no bound on `T_c` is automatic for **every** optimum; this example is
not a fractional-deficit counterexample.

## 2. A genuine two-cycle half-merger when intersections are small

Let `H` be 2-vertex-connected, and let `A,B` be simple cycles in `H` with
`|V(A) intersect V(B)|<=2`. For arbitrary nonnegative edge weights `u,v`,
there is a simple cycle `C` in `H` with
\[
 u(C)\ge\tfrac12 u(A),\qquad v(C)\ge\tfrac12 v(B).              \tag{6}
\]
The same is trivial when `A=B`.

**Proof.** If `A,B` are disjoint, Menger's theorem supplies two
vertex-disjoint paths between them with distinct endpoints and interiors
outside the cycles. Take the heavier `u`-arc of `A` between its two
endpoints and the heavier `v`-arc of `B` between its endpoints, and join
these with the paths. Their interiors are disjoint, so the result is a
simple cycle satisfying (6).

If the cycles meet at exactly one vertex `w`, `H-w` is connected. A
shortest path between `A-w` and `B-w` has interiors outside `A union B`;
join it to the heavier `u`-arc from `w` to its endpoint on `A` and the
heavier `v`-arc from `w` to its endpoint on `B`. If they meet at exactly
two vertices, combine the heavier arc of each cycle between those vertices.
The only degenerate possibility is that both chosen arcs are the same
single common edge. Then `A` itself has all of `u(A)` and at least half of
`v(B)`, so it is a valid output. ∎

## 3. Linear fractional heavy covers for a new block condition

Let `0<c<1/8`. Suppose every nonbridge block `H` of `G` with a cycle of
original mass at least `2c` has a chosen such cycle `B_H` for which **every
original-`c`-light cycle in `H` intersects `B_H` in at most two vertices**.
No evenness or bounded degree is assumed. Then
\[
 \boxed{h_c(G)\le\left(1+\frac{2}{1-8c}\right)r(G).}            \tag{7}
\]
Combining (7) with (4) is an unconditional optimal-dual inequality for this
class, provided its right-hand side retains the actual value of `T_c(y)`.
In particular, it is `O(n)` if the negative maxima satisfy either of the
fixed-`K` conditions after (4). Neither the block hypothesis nor that
negative-scale condition is asserted for arbitrary graphs.

**Proof.** Consider a block `H` with `b` vertices and anchor `B_H`. Let
`ell>=0` be any edge lengths on `H` satisfying `ell(C)<=1` on every
original-`c`-heavy cycle in `H`. Bondy--Fan gives a cycle `A` with
`ell(A)>=2 ell(E(H))/(b-1)`. If `A` is heavy, `ell(A)<=1`. If it is
light, the intersection hypothesis and (6), with `u=ell` and
`v_{uv}=(D_u^{-1}+D_v^{-1})/2`, produce a cycle with `ell(C)>=ell(A)/2`
and `W_G(C)>=W_G(B_H)/2>=c`; hence `ell(A)<=2`. In either case
`ell(E(H))<=b-1`. Finite LP duality gives a fractional cover of all
`H`-edges by its actual original-heavy cycles with total coefficient at
most `b-1`.

Every edge of a nonbridge block lacking a `2c`-heavy cycle, and every
bridge, is unsupported by `2c`-heavy cycles in all of `G`, because a
simple cycle lies within one block. The deletion theorem at `F=empty` and
threshold `2c<1/4` bounds their total number by
`2r(G)/(1-8c)`. Cover these edges singly. The block ranks `b-1` sum to at
most `r(G)`, including disconnected hosts, and (7) follows. ∎

### 3.1. An even dense family not covered by an anchor vertex or edge

Fix `0<c<1/8`. Choose even `D>3/c`, put `m=ceil(4cD)`, and take anchors
`v_0,...,v_{m-1}`. For each index `i mod m`, form a clique `K_{D+1}` on
`v_i,v_{i+1}` and `D-1` private vertices. Different cells share only their
common anchor vertices and have disjoint edges. Thus
\[
 n=mD,\qquad |E|=mD(D+1)/2,\qquad D_{v_i}=2D,\quad
 D_{\rm private}=D.                                             \tag{8}
\]
The graph is even and 2-connected. The anchor cycle
`B=(v_0,...,v_{m-1})` has mass `m/(2D)>=2c`. A simple cycle meeting more
than one clique cell traverses the whole cyclic chain and hence contains
all anchor vertices; it is `2c`-heavy. Every light cycle is therefore
contained in one cell and meets `B` in at most two vertices. The condition
of (7) holds.

Conversely, every edge lies in a triangle of its cell, of mass at most
`3/D<c`. Therefore no vertex or edge of this block is an anchor whose
containing cycles are all `c`-heavy; the rooted cover lemma from
`HeavyDual184Research.md`, §5, does not directly cover this block. As
`D` grows, `m=Theta_c(D)`, `n=Theta_c(D^2)`, and
`|E|=Theta_c(n^{3/2})`. Each cell nevertheless has a Walecki Hamilton
partition; every cell-Hamilton cycle has original mass exactly
`2/(2D)+(D-1)/D=1`. Hence the host actually has `p_1^{int}=0`. This is a
nonvacuous test of the cover condition, **not** a packing counterexample or
a new general rounding theorem.

### 3.2. Balanced external routes charge weak negative mass

There is also an exact signed comparison that does not require optimality,
a negative gap, or a cover hypothesis. Let `A` be a set of `a>=3` vertices
spanning a clique, and put `M_A=sum_{v in A}1/D_v`. Let `P` range over
simple paths with distinct endpoints in `A`, **at least one internal vertex**,
and all internal vertices outside `A`. Equivalently, no route edge lies in
`G[A]`. This excludes a single clique edge, whose load would add a
nonuniform core contribution to the formula below. Give these paths
nonnegative weights `x_P` such that:

* `M_A+sum_{v in P^o}1/D_v>=c` whenever `x_P>0`;
* their edge loads `ell_e=sum_{P contains e}x_P` are at most 1; and
* every unordered pair `{u,v} subset A` receives the same endpoint weight
  `sum_{P:u<->v}x_P=t`.

Set `lambda=t(a-1)`, `k=t binom(a,2)`, and
`Y_A=sum_{e in E(G[A])}y_e`. Then **every** signed assignment satisfying
the heavy-cycle constraints, even without `y_e<=1`, obeys
\[
 \boxed{\lambda Y_A+\sum_{e\notin E(G[A])}\ell_e y_e\le0.}  \tag{8a}
\]
In particular, with positive and negative parts of `y`,
\[
 \boxed{\lambda Y_A+\sum_{e\notin E(G[A])}\ell_e(y_e)_+
 \le\sum_{e\notin E(G[A])}\ell_e(-y_e)_+
 \le N_-^{\rm out}.}                                           \tag{8b}
\]
When `Y_A>0` and `lambda>=1`, negative magnitude outside the core pays at
least the entire positive core sum, irrespective of the size of individual
negative entries. The paths may overlap on vertices without restriction;
only their fractional **edge** loads are bounded. The comparison by itself
does not charge positive outside edges of zero path load and therefore is
not a universal deficit proof.

**Proof.** For each path `P` from `u` to `v`, average uniformly over the
Hamilton `u`--`v` paths of the core clique and close each by `P`. These
are actual simple cycles of mass `M_A+sum_{P^o}1/D_v>=c`, since `P`'s
interior is outside `A`. Sum their signed dual inequalities with coefficient
`x_P`. Uniform endpoint weights and clique symmetry make every core edge's
load equal to `2k/a=t(a-1)=lambda`: a Hamilton path has `a-1` edges among
`binom(a,2)` possible core edges. The outside edge load is exactly
`ell_e`. This proves (8a); splitting signs and using `ell_e<=1` gives
(8b). ∎

The hypothesis has necessary **cut and original-degree budgets**. If
`H=G-E(G[A])`, then for any vertex set `U` with `S=U intersect A`,
\[
 t|S|(a-|S|)\le |\delta_H(U)|,                                  \tag{8c}
\]
because every route with separated endpoints crosses the cut. Also,
\[
 \boxed{k(c-M_A)_+\le\frac{|V(G)\setminus A|}{2}.}             \tag{8d}
\]
For (8d), sum the internal-vertex potential of the routes with their
coefficients. The weighted number of uses of an outside vertex `v` is half
its incident route load, at most `D_v/2`; after division by `D_v`, each
outside vertex used by a route contributes at most `1/2`. An isolated
outside vertex contributes zero. Neither budget is claimed sufficient for
the existence of a balanced route family.

**Dense globally overlapping certificate.** For any even `a>=4`, take
`b=6a+1`, `G=K_{a+b}`, the first `a` vertices as `A`, and `c=1/5`.
Then `G` is even, `D_v=7a`, and `M_A=1/7<c`. Walecki's decomposition
of `K_b` supplies `k=a/2` edge-disjoint Hamilton paths on the outside
vertices after deleting one edge from each of `k` factors. Every such
outside path visits **all** `b` outside vertices. Join its two ends to a
uniform ordered pair of distinct vertices of `A`, with coefficient
`1/[a(a-1)]` for each choice. Thus every endpoint pair has weight
`t=1/(a-1)` and `lambda=1`. Each used edge internal to an outside
Hamilton path has load 1; a cross edge has load at most `k/a=1/2`. All
resulting core-Hamilton extensions are actual Hamilton cycles of `G`, hence
heavy. The `k` outside
paths share every outside vertex, so this is an unbounded vertex-overlap
comparison, not a disjoint-cell summation.

For an explicit feasible **weak** signed dual, put `y=a^{-2}` on core
edges, `y=-(a-1)/(2a^2)` on cross edges, and `y=0` on outside edges. A
core-only cycle has mass at most `1/7<c`; any mixed cycle has at most
`a-1` core edges and at least two cross edges. Hence all heavy-cycle
constraints hold. Every routed Hamilton cycle has signed sum 0, and (8b)
is an equality:
\[
 Y_A=\frac{a-1}{2a}
   =\sum_{e\notin E(G[A])}\ell_e(-y_e)_+.
\]
All negative entries are `Theta(1/n)` while their **total** negative
magnitude is `Theta(n)`. The dual objective is negative, and Walecki
partitions all of `G` into original-1-heavy Hamilton cycles; this is not a
fractional-deficit example. The verifier checks literal route loads, cuts,
and actual cycles. The required route family is not constructed in an
arbitrary graph, so the weak-credit gap remains.

## 4. Conditional reduction from a global two-cycle merger

For `alpha>0`, consider the following unproved assertion:

> **M(alpha).** In every 2-vertex-connected simple graph, for every two
> simple cycles `A,B` and arbitrary nonnegative edge weights `u,v`, some
> simple cycle `C` satisfies `u(C)>=alpha u(A)` and
> `v(C)>=alpha v(B)`.

If M(alpha) holds for some fixed `alpha` and `0<c<alpha/4`, the same
Bondy--Fan argument as in §3, now without any intersection restriction,
gives
\[
 \boxed{h_c(G)\le
 \left(\frac1{2\alpha}+\frac{2}{1-4c/\alpha}\right)r(G).}    \tag{9}
\]
Indeed call a block robust if it contains a cycle of mass `c/alpha`.
Merger with such a cycle turns the Bondy--Fan `ell`-cycle into an actual
`c`-heavy cycle retaining an `alpha` fraction of its `ell`-weight, giving
fractional cover cost at most `(b-1)/(2alpha)` in that block. All remaining
edges are unsupported at threshold `c/alpha<1/4` and are covered by at
most `2r(G)/(1-4c/alpha)` singletons. Formula (4) then gives a linear
fractional packing deficit for optimal duals with `T_c(y)=O(1)`.

This is a **conditional** statement. We have not established M(alpha)
for any fixed positive alpha, and (9) does not follow unconditionally
from this note. It would still only handle bounded `T_c(y)`, not arbitrary
weak-negative optimal duals or global integral rounding.

## 5. More than one-third simultaneous retention is impossible

For every fixed `alpha>1/3`, we now give an **even host**, a 2-connected
block, an arbitrary nonnegative length `ell`, and two cycles `A,B` for
which no simple cycle retains `alpha` of both `ell(A)` and `W_G(B)`.
Thus M(alpha) fails even when the second weight comes from original host
degrees. In particular, replacing the discredited one-half shortcut by a
constant larger than one-third is also invalid.

On base vertices `0,1,2,3`, take two edge-disjoint (as paths) 4-cycles
\[
 A=(0,1,2,3),\qquad B=(1,3,0,2),
\]
subdividing **each** of their eight base edges once, including parallel
base pairs. This makes a simple 2-connected 12-vertex core. Put length 1 on
one edge of each of the three `A` subdivision paths for base pairs
`01,12,30`, and zero on all other edges. On `B`, mark the subdivision
vertices of the three paths for pairs `30,02,21`. The three marked `B`
vertices have core degree 2. The other nine core vertices have degree 2
or 4.

Choose an even integer `D>=8`, and raise each of those nine vertices to
original degree `D` using private triangles. Each new triangle meets the
core only in its base vertex; the three marked `B` vertices remain of
degree 2. The host is simple, connected, and even, with
\[
 n=9D-14,\qquad \ell(A)=3,\qquad W_G(B)=\tfrac32+\frac5D.     \tag{10}
\]
Every simple cycle is either in the core or is one private triangle. A
core cycle projects to a simple multigraph cycle on at most four base
vertices, hence uses at most four of the subdivided base paths. It cannot
use two length-marked `A` paths **and** two marked `B` paths: that would
require four marked base edges, but the marked base-pair graph has only
one marked neighbor of vertex 3. Any 4-cycle through vertex 3 must use
an unmarked `13` or `23` path. Two- and three-edge base cycles have fewer
than four paths.

Therefore every core cycle with `ell(C)>=2` contains at most one marked
`B` vertex. It has at most eight core vertices, so
\[
 W_G(C)\le\tfrac12+\frac7D.                                   \tag{11}
\]
If it contains no marked `B` vertex then `W_G(C)<=8/D`, which is no larger
than (11) for `D>=2`. A cycle with `ell(C)<=1` retains at most one-third
of `ell(A)`, and a private triangle has zero length. Thus every cycle
satisfies
\[
 \min\!\left\{\frac{\ell(C)}{\ell(A)},\frac{W_G(C)}{W_G(B)}\right\}
 \le\frac{D+14}{3D+10}.                                        \tag{12}
\]
Equality is attained by the subdivided base cycle using `A`-paths
`01,12,23` and the `B`-path `30`: it has length 2 and mass `1/2+7/D`.
For `D>=8`, `(D+14)/(3D+10)<2/3`, so its minimum in (12) is exactly the
right-hand side. This right-hand side decreases to `1/3`. Choosing an even
`D` large enough that it is `<alpha` gives the claimed counterexample.
For example, `alpha=17/50` and `D=532` give the exact maximum `273/803`
which is `<17/50`.

This obstruction concerns a **two-cycle comparison**, not the fractional
packing deficit: private triangles alone create no superlinear fractional
counterexample. It also does not disprove M(alpha) for `alpha<=1/3`.

### 5.1. A tempting three-arc proof also fails

One might split each reference cycle into three paths of equal weight and
try to find a cycle containing one entire path from each partition. This
stronger assertion is false. Take two edge-disjoint subdivided base cycles
\[
 A=(0,1,2,3,4,5),\qquad B=(5,2,4,0,3,1),
\]
again giving distinct subdivision vertices even for common base pairs.
Split each reference into three consecutive two-base-edge paths:
\[
 \begin{array}{lll}
 A_1=0\! -\!1\! -\!2,&A_2=2\! -\!3\! -\!4,&A_3=4\! -\!5\! -\!0,\\
 B_1=5\! -\!2\! -\!4,&B_2=4\! -\!0\! -\!3,&B_3=3\! -\!1\! -\!5.
 \end{array}
\]
For the nine pairs, respectively, the following shared base vertices are
internal to at least one of the two paths:
\[
 \begin{pmatrix}2&0&1\\2&3&3\\5&0&5\end{pmatrix}.
\]
At any such vertex, a simple cycle containing both paths would have to
use at least three distinct incident edges, impossible. Assign each base
path weight 1 in its own color, so each of the three paths in each
partition has exactly one-third of the corresponding reference weight.
No cycle contains one whole path of each color. Nevertheless a cycle can
retain one-third of each weight by combining *parts* of these paths; the
verifier displays one among all 63 actual simple core cycles. Thus this
is not a counterexample to M(1/3), only to the entire-arc shortcut.

## 6. Reproducibility and unresolved gap

From `/workspace/leanproject` run

```text
python3 -B Submission/HeavyResolution184ResearchMergerVerify.py
sha256sum Submission/Spec.lean
```

The verifier checks actual cycles in all small 2-connected graphs for the
small-intersection merger, exact primal/dual examples for (3)--(4), the
full even overlapping-clique family including original degrees and actual
Hamilton cycles, and every core-cycle signature plus all private triangles
in several exact `alpha>1/3` counterexamples. These finite checks do not
prove M(alpha) or the universal packing claim. The precise remaining gap is
that neither an `O(n)` bound on `h_c(G)` for arbitrary graphs nor a uniform
bound on `T_c(y)` for an arbitrary optimal dual has been established.
