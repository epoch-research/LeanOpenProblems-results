# Global fractional switches for cycle partitions

## Status and main conclusions

This is a mathematical research note, **not a proof or disproof** of the
Erdős–Gallai cycle-partition conjecture in `Submission/Spec.lean`. The
specification was not edited. All graphs are finite and simple unless an
auxiliary multigraph is explicitly introduced. A piece is a simple cycle or a
single edge. Let

\[
 \tau(G)=\min\{\text{number of pieces in an edge partition of }G\},\qquad
 \phi(G)=\min\left\{\sum_P x_P:\ \sum_{P\ni e}x_P=1,\ x_P\ge0\right\}.
\]

Here `c(G)` counts all connected components, including isolated vertices.
Pyber's cover theorem, applied carefully to the positive part of a **signed**
dual solution, gives `phi(G) <= n-c(G)`; see `LPGapResearch.md`. The question
is whether an arbitrary fractional solution can be exchanged globally for a
partition with an additive `O(n)` cost, using an actual graph invariant rather
than the number of LP support coordinates. No such universal exchange is
proved here. It would imply the open conjecture: conversely, the conjecture
would imply `tau <= A phi + Bn` for suitable constants. In particular, a
multiplicative-only bound is already false by the Petersen rings in the two
prior LP notes.

The results below give both a genuine restricted switch and several precise
obstructions to natural extensions.

* For a half-integral partition, an exact conflict-graph theorem gives the
  feasible support-only rounding, the rank and saturation torsion, and an
  exact **maximum-cut formula** for both signed and `GF(2)` discrepancy. A
  basic half solution has no bipartite conflict component.
* Even optimal basic solutions cannot in general be assumed half-integral.
  A concrete **even** 25-vertex graph has `phi=10/3`, whereas its best
  half-integral fractional partition has value `7/2`; it nevertheless has a
  9-cycle partition. The lower bound is an explicit feasible dual
  certificate, and all cycles are given below.
* A **global odd-bundle switching theorem** rounds a substantial family of
  half-integral solutions. Its parity correction is charged to a forest in an
  auxiliary endpoint graph and therefore to the contraction drop of graphic
  rank, at most `n-c(G)`. Its other error term is the *excess cycle-space
  nullity* created when entire paths are lifted through intersecting
  vertices. The theorem includes more than theta graphs.
* An explicit dense family has an optimal basic half solution with quadratic
  fixed-support discrepancy; a single global exchange nevertheless attains
  the exact integral optimum. A separate coded even family forces the
  switching theorem's natural nullity **certificate** to be quadratic for
  every whole-branch choice, although the true partition number is `O(n)`.
* For a dense overlay of Petersen rings, every local link defect is zero, yet
  **every actual** `P`-piece partition with `b` cross-layer transitions obeys
  `P+2b >= kp^2`. Since a partition with `P=O(n)` exists, it must change
  `Omega(n^2)` local transitions. This is a lower bound for actual output,
  not just an `l_1` distance from a prescribed LP support.
* Rounding a very sparse-overlap `GF(2)` identity with an `O(n)` additive
  charge is already equivalent to the full conjecture. The obvious monotone
  envelope of `phi` collapses to graphic rank. A separate one-Euler-trail
  example shows why counting only closed trails, or paying for each changed
  transition, cannot control simple cycles.

The examples do **not** rule out a global operation changing quadratically
many transitions at once while charging only linearly many output pieces or a
more subtle telescoping invariant. This is precisely the remaining gap.

### Even reduction and its limitation

For any graph, choose a spanning-forest `T`-join for the odd-degree vertices;
it has at most `n-c(G)` edges. Removing those edges leaves an even graph.
Conversely, in a partition of an even graph the singleton-edge subgraph is
even and can itself be partitioned into cycles without increasing the piece
count. Thus the ordinary conjecture reduces to even graphs with an additive
rank budget. **However**, deleting the `T`-join need not preserve a prescribed
fractional solution or its half-integral/bundle structure. The reduction does
not by itself provide the switch sought here.

## 1. Half-integral supports: cuts, rank, and 2-torsion

Let `x` be any feasible cycle/edge partition with weights in
`{0,1/2,1}`. Weight-1 pieces are pairwise edge-disjoint and disjoint from
the other positive pieces; remove them temporarily. Each remaining graph
edge belongs to exactly two **distinct** half-pieces. Define a loopless
multigraph `J`: its vertices are the half-piece labels and an original edge
is a labelled edge joining the two half-pieces containing it. Parallel edges
are allowed. There are no isolated label vertices. Let `B` be the `|E(J)|`
by `|V(J)|` unsigned incidence matrix, so each row has two 1s.

### Theorem 1: exact structure

1. Selecting only original half-pieces partitions the remaining graph iff
   every component of `J` is bipartite. In a bipartite component select its
   smaller color class. The resulting partition has cost at most the input
   fractional cost.
2. If `b` is the number of bipartite components, then
   `rank_R(B)=|V(J)|-b`. Consequently the original half-integral point is a
   basic feasible solution iff **every** component of `J` is non-bipartite.
   In an *optimal* half solution, the two color classes of each bipartite
   component have equal size.
3. Let `h` be the number of non-bipartite components, `L=B Z^{V(J)}`, and
   `L_sat=span_Q(L) intersect Z^{E(J)}`. Then
   \[
       L_{\rm sat}/L\cong(\mathbb Z/2\mathbb Z)^h.                 \tag{1}
   \]
   The all-ones edge vector of each non-bipartite component is a nonzero
   2-torsion class. The same componentwise vectors are independent
   obstructions modulo the `GF(2)` support span.
4. Give each original edge a nonnegative discrepancy weight `w_e`. Then
   \[
   \begin{aligned}
   \min_{z\in\mathbb Z^{V(J)}}\sum_{ij\in E(J)}w_{ij}|1-z_i-z_j|
   &=\min_{z\in\mathbb Z^{V(J)}}\sum_{ij}w_{ij}[z_i+z_j\ne1]\\
   &=\min_{z\in\mathbb F_2^{V(J)}}\sum_{ij}w_{ij}[z_i+z_j\ne1]\\
   &=w(E(J))-\operatorname{MaxCut}_w(J).                          \tag{2}
   \end{aligned}
   \]
   This is an exact discrepancy formula for the prescribed support, not a
   lower bound on unrestricted cycle exchanges.

**Proof.** A support-only choice has 0/1 variables `z_i` satisfying
`z_i+z_j=1` for every edge of `J`, exactly a bipartition. One of its color
classes has size at most half the component's vertices.

The kernel equation `a_i+a_j=0` alternates along edges: a connected bipartite
component has a one-dimensional kernel, while an odd cycle forces `a=0`.
The singleton columns of the full partition LP form an identity matrix, so
positive columns are a basic support exactly when they are independent.
For an optimal solution, a small signed perturbation along a bipartition
kernel is feasible in both directions; the objective derivative must vanish.

For (1), suppose rational coefficients `a_i` have all sums `a_i+a_j`
integer. On a connected bipartite component their fractional parts alternate
between `theta` and `-theta`; subtracting the real bipartition kernel makes
all coefficients integral. On a non-bipartite component an odd cycle forces
`2 theta=0 mod 1`, leaving exactly the integer and common-half-integer
coefficient classes. Different components occupy disjoint edge coordinates.
The all-ones vector is the image of all coefficients `1/2`, and the odd
cycle equations exclude an integer or binary preimage.

For (2), the equations exactly satisfied by arbitrary integer `z` form a
bipartite subgraph, since an odd cycle would force `z_i=1/2`. Thus the
weight of unsatisfied rows is at least total weight minus maximum cut, and
`l_1` error is no smaller. Conversely, assign `z_i` to the 0/1 sides of a
maximum cut: precisely the non-cut edges have error of magnitude one. The
same equations over `GF(2)` say that the edge is cut. ∎

This generalizes the four-Hamilton-cycle `K_4` calculation in
`GlobalExchange184Research.md`. It also shows why one cannot simply sum a
cost for each non-bipartite component: new cycles may mix edge-disjoint
conflict components at their shared original vertices.

## 2. Even optimal solutions need not be half-integral

The half-integral case is not a harmless normal form, even for a connected
even simple graph and an optimal basic solution.

### 2.1 A useful evenification observation

Suppose a simple graph `H` has circumference at most `L>=3` and has a
cycle-only fractional exact partition of cost `|E(H)|/L`. Replace each edge
`uv` by both the old edge `uv` and a private two-edge path `u-z_uv-v`. Call
this graph `D(H)`. It is simple and even, with `|V(H)|+|E(H)|` vertices.
The two edge-disjoint copies of the fractional cycle solution give
`phi(D(H)) <= 2|E(H)|/L`.

For the reverse inequality assign dual weight `1/L` to each old edge and
`1/(2L)` to each of the two private-path edges. Every cycle of `D(H)` is
exactly one of the edge triangles, or projects to a simple cycle of `H`:
a simple cycle cannot visit an old vertex twice, and the only cycle using
exactly two old vertices is an edge triangle. Its dual weight is respectively
`2/L <= 1` or at most `L/L=1`; each singleton constraint also holds. Hence

\[
          \phi(D(H))=2|E(H)|/L.                                  \tag{3}
\]

### 2.2 Explicit Petersen example

Let `P` be the Petersen graph, with outer 5-cycle `0 1 2 3 4`, spokes
`i (i+5)`, and inner 5-cycle `5 7 9 6 8`. It has 15 edges and no Hamilton
cycle. For the latter, a Hamilton cycle would use 0, 2, or 4 spokes: 0 is
disconnected, 2 would require their indices to be adjacent in both the outer
and inner 5-cycles, and 4 produce two disjoint 5-cycles. The following ten
9-cycles contain **each edge exactly six times**:

```text
0 1 2 7 5 8 6 9 4       0 1 2 3 8 5 7 9 4
0 1 2 3 4 9 6 8 5       0 1 6 8 3 4 9 7 5
0 1 6 8 3 2 7 9 4       0 1 6 9 7 2 3 8 5
0 4 3 8 6 1 2 7 5       0 4 3 2 1 6 9 7 5
0 4 3 2 7 9 6 8 5       1 2 7 5 8 3 4 9 6
```

Giving them weight `1/6` and using the uniform dual weight `1/9` proves
`phi(P)=15/9=5/3`. They are linearly independent: on rows
`01,04,05,12,16,23,27,34,38,57` their incidence determinant is `-48`. Thus
this is an **optimal basic** solution.

For context, the minimum *half-integral* fractional cost of `P` is `5/2`.
The following five cycles each with weight `1/2` cover every edge exactly
once:

```text
0 1 2 7 9 6 8 3 4       0 1 6 8 5       0 4 9 7 5
1 2 3 4 9 6             2 3 8 5 7
```

To prove the lower bound, a half-integral cost is a multiple of `1/2` and
`phi=5/3`, so only cost 2 needs exclusion. At cost 2, a positive
half-singleton would make the total covered edge mass at most
`9*2-8*(1/2)=14<15`; hence there are no singletons. A weight-1 cycle is also
impossible: after its edges are removed, each vertex on it has residual
degree 1, and those edges cannot be covered by residual cycles. Thus four
half-cycles would double-cover the cubic graph. At every vertex exactly three
of the four cycles occur, and the three incident edges have the three label
pairs from those labels. Color the six label pairs by the three perfect
matchings of `K_4`. The three pairs at each vertex receive distinct colors,
so this would 3-edge-color `P`. But `P` has girth 5 and is non-Hamiltonian;
the complement of a perfect matching is necessarily two 5-cycles, whereas
the union of two colors in a 3-edge-coloring has only even cycles. This is a
contradiction.

Now take `G=D(P)`. Its original vertices have degree 6 and its 15 private
vertices degree 2. By (3),

\[
 \boxed{|V(G)|=25,\quad \phi(G)=10/3,\quad \phi_{1/2}(G)=7/2.}  \tag{4}
\]

Here `phi_{1/2}` means the minimum over half-integral fractional solutions,
not an integer optimum. The ten cycles above and their private-path lifts,
each with weight `1/6`, give the value `10/3` and are independent on disjoint
edge rows, hence constitute an optimal basic solution. No half-integral
solution can have cost below `7/2` because its cost is a half-integer.
For the matching upper bound, label the 15 private vertices `10,...,24` in
lexicographic order of the old edges

```text
01 04 05 12 16 23 27 34 38 49 57 58 68 69 79.
```

The following seven simple cycles, each at weight `1/2`, cover every edge of
`G` exactly twice before weighting:

```text
0 1 13 2 15 3 18 8 5 20 7 9 4
0 1 2 16 7 9 23 6 22 8 21 5 12
0 10 1 14 6 23 9 19 4 17 3 8 21 5
0 10 1 14 6 9 24 7 2 3 4 11
0 11 4 3 18 8 22 6 1 13 2 16 7 5 12
0 4 9 6 8 3 2 7 5
1 2 15 3 17 4 19 9 24 7 20 5 8 6
```

There is also an actual 9-cycle partition: take the five edge triangles over
the spokes and the direct and subdivided copies of the two pentagons. Thus
(4) is a counterexample to *exact optimal half-integral reduction*, not to an
additive-linear rounding bound. Gluing `r` copies of `G` at one vertex keeps
all cycles within their original blocks, so `phi=10r/3`,
`phi_{1/2}=7r/2`, and the unavoidable extra half-integral cost is `r/6` on
`24r+1` vertices. This remains only linear.

For another small warning, `K_5` itself has six Hamilton cycles with weight
`1/3` giving an optimal basic solution of value 2; the verifier gives a
`6 x 6` incidence minor of determinant 3. `K_5` also has an integral optimum,
so this latter example concerns a *prescribed* optimum, not all optima.

## 3. A global odd-bundle switch with a graphic-rank charge

### 3.1 The theorem

A `d`-**path bundle** consists of `d>=2` pairwise internally vertex-disjoint
simple paths from a terminal `u` to a distinct terminal `v`. Within a bundle
the paths are edge-disjoint. Bundles may share vertices, including terminals,
but their **edge sets are disjoint**. Let `H` be their union, write their
branch counts as `d_i`, and put

\[
        F_0=\frac12\sum_i d_i,\qquad
        I=\{i:d_i\text{ odd}\},\qquad k=|I|.                    \tag{5}
\]

There is a natural fractional exact partition of cost `F_0`: cyclically order
all branches in each bundle and put weight `1/2` on the union of each pair of
consecutive branches. For `d_i=2` the two identical cycles combine to weight
1. Every branch occurs twice. For odd `d_i`, the conflict component is an odd
cycle with parallel edges, and hence its half-columns are independent.

For each `i in I` select one whole branch `P_i` of length `ell_i`. Form a
labelled loopless auxiliary multigraph `M` on `V(H)`, with edge `i=u_iv_i`.
Let `F subset I` make `M-F` even. Partition `M-F` into simple multigraph
circuits `D`; a two-edge parallel digon is allowed. Lift each `D` by replacing
its labelled edges by the corresponding selected paths. The result is a
closed **edge-simple trail** `W_D` in `H`. Let `m_D(v)` be the number of
cyclic occurrences of `v` in the trail, and define

\[
 X_D=\sum_v(m_D(v)-1)_+.
\]

**Theorem 2 (global bundle switch).** There is an actual cycle/singleton
partition of `H` with

\[
 \boxed{\tau(H)\le F_0+
        \sum_{i\in F}(\ell_i-\tfrac12)+\sum_D X_D.}             \tag{6}
\]

Moreover `F` can be chosen inside a spanning forest of `M`, so
`|F| <= r(M) <= r(H)=|V(H)|-c(H)`. In particular, if the chosen branches of
`F` all have length at most `L`, then

\[
 \tau(H)\le F_0+(L-\tfrac12)r(M)+\sum_D X_D.                   \tag{7}
\]

If `H` is even, `M` is even and one may take `F=empty`. The term `X_D` is a
graph invariant of the lifted edge set, not a count of changed LP columns:
if `K_D` is the connected subgraph consisting of the edges of `W_D`, then

\[
 X_D=|E(K_D)|-|V(K_D)|=\beta(K_D)-1,\qquad
 \beta(K)=|E(K)|-|V(K)|+c(K).                                   \tag{8}
\]

**Proof.** In every even bundle pair its branches into `d_i/2` simple cycles.
In each odd bundle set the selected `P_i` aside and pair all its other
branches into `(d_i-1)/2` simple cycles. There are exactly `F_0-k/2` of
these local cycles; they are edge-disjoint.

Singletonize every selected path with label in `F`. For a multigraph circuit
`D` of `M-F`, concatenating its paths with appropriate orientations is a
closed trail; the bundle edge-disjointness guarantees that no graph edge is
repeated. If a closed edge-simple trail repeats a vertex, split it at two
occurrences into two shorter closed edge-simple trails. Iterating produces
simple cycles. Initially its total excess is `X_D`; after a split the sum of
the two excesses decreases by at least 1, because the split vertex belongs
to both new trails. Thus at most `1+X_D` simple cycles are produced. All
resulting pieces are edge-disjoint and cover all edges of `H`.

Every circuit of loopless `M-F` has at least two edges, so the number of
circuits is at most `(k-|F|)/2`. The resulting piece count is therefore at
most

\[
 F_0-k/2+\sum_{i\in F}\ell_i+|\mathcal D|+\sum_D X_D,
\]

which is (6). Construct `F` by the usual leaf-to-root parity rule in a
spanning forest of `M`, with target the odd-degree vertices of `M`. It is a
forest and has at most `r(M)` edges. Every `M` edge joins vertices connected
in `H`, so `r(M)<=r(H)`.

The parity statement remains valid even when a terminal of one bundle is an
internal vertex of another: each internal occurrence contributes degree 2,
and each odd bundle contributes 1 at each of its endpoints. Finally the
number of cyclic vertex occurrences in `W_D` is its length, `|E(K_D)|`,
which proves (8). ∎

**What telescopes, and what does not.** Add the edges of `M` virtually to
`H`; they do not change its components or graphic rank. Since `F` is a
forest, its virtual edges can be contracted one by one, and each contraction
lowers the graphic rank by exactly one. The resulting graph quotient may have
multiedges and loops; its total rank drop is `|F|`. This is an actual
telescoping rank ledger on graphs, not on cycle-support coordinates. It is
*not* claimed to be an edge-deletion residual of the original partition
problem. The coefficient `ell_i-1/2` can be large, and for even `H` the
entire difficulty is the excess term `sum X_D`. Formula (8) is an upper-bound
accounting device:
removing one long cycle can reduce cycle-space nullity by far more than one.
A large `X_D` is **not** by itself a lower bound on the number of cycles.

### 3.2 A matching corollary for shared terminals

Suppose all `k` odd bundles have the same terminals `u,v`, and `k>=2` is
even. (When `k=0`, the even bundles pair locally.) For two distinct bundles
write

\[
 w_{ij}=\min_{a,b}|\operatorname{int}(P_{ia})\cap
                       \operatorname{int}(P_{jb})|.
\]

For any perfect matching `M_0` of the bundles, select the minimizing pair of
branches for each matched pair. The endpoint multigraph circuits are digons,
and Theorem 2 gives

\[
       \tau(H)\le F_0+\sum_{\{i,j\}\in M_0}w_{ij}.              \tag{9}
\]

In particular, if the **whole-branch compatibility graph** (an edge means
some two branches have disjoint interiors) has a perfect matching, the switch
has zero excess and costs at most `F_0`.

Let `h_v` count odd bundles having `v` internally, and take a uniform random
perfect matching. Since branches within one bundle have disjoint interiors and
all odd bundles have at least three branches,

\[
 \boxed{\tau(H)\le F_0+
        \frac{1}{9(k-1)}\sum_{x\in V(H)\setminus\{u,v\}}\binom{h_x}{2}.}        \tag{10}
\]

Indeed, the minimum of the `d_i d_j` branch-intersection counts is at most
their average, which is at most one ninth of the number of their common
internal vertices; each pair is matched with probability `1/(k-1)`. Thus a
linear second-moment bound on the *graph vertex congestion* suffices. The
next sections show why neither perfect compatibility nor this sufficient
nullity budget holds automatically.

## 4. A quadratic support obstruction defeated by one global switch

Let `t` be positive and even, put `p=2t`, and take three parts `A,B,C`, each
a copy of `Z_p`, together with `u,v`. For `r=0,...,t-1` use the Hamilton path
of `K_p`

\[
 P_r=(r,r-1,r+1,r-2,r+2,\ldots,r-(t-1),r+(t-1),r-t)\pmod p.
\]

These `t` paths partition `K_p`: their successive edge endpoint sums are
alternately `2r-1` and `2r` modulo `2t`, and together cover every unordered
pair with those sums exactly once. Their first and last endpoints are all
distinct. For each `r`, make a theta `Theta_r` by taking one copy of `P_r` in
each of `A,B,C`, adding an edge from `u` to each first endpoint and from each
last endpoint to `v`. The thetas are edge-disjoint and spanning. The graph
has

\[
 n=3p+2,\quad d(u)=d(v)=3t,\quad d(x)=p\text{ otherwise};
\]

it is even. The three half-cycles of each theta give cost `3t/2`. This is
optimal by the degree-`3t` bound at `u`: any cycle uses at most two incident
edges, and a singleton at most one. It is a basic solution, since one row
from each branch gives a `3 x 3` cycle-incidence block of determinant `2`.

Pair `r,s`. Use the cycles `B_r union C_r`, `A_s union C_s`, and the **new**
cycle `A_r union B_s`. The latter is simple because its two branches lie in
different parts. These three cycles cover both thetas. Therefore

\[
               \boxed{\tau(H)=\phi(H)=3t/2.}                     \tag{11}
\]

In contrast, each branch has `p+1` edges and each theta's conflict graph is
a triangle with that multiplicity. The maximum-cut formula (2) gives exact
signed `l_1`, signed Hamming, and `GF(2)` Hamming discrepancies

\[
                t(p+1)=\Theta(n^2).                              \tag{12}
\]

Every theta solved in isolation needs one cycle plus all `p+1` edges of a
leftover branch as singletons, so the sum of isolated optima is
`t(p+2)=Theta(n^2)`. Each theta is spanning; independently charging its
graphic rank would also cost `t(n-1)=Theta(n^2)`, although the rank of their
union is only `n-1`. The new cross-bundle cycles avoid both charges.

### A small obstruction to whole-branch matching

The compatible-matching condition is sufficient, not necessary. There are two
edge-disjoint common-terminal thetas on vertices `0,...,10`, terminals
`9,10`, with branches

```text
9 0 2 1 10     9 4 3 5 10     9 8 7 6 10
9 6 3 0 10     9 1 7 4 10     9 5 2 8 10.
```

Every branch in the first row meets every branch in the second internally.
Yet the following three cycles partition all 24 edges:

```text
4 10 0 2 1 9 8 7
0 3 6 10 8 2 5 9
3 4 9 6 7 1 10 5.
```

The degree-6 terminal gives the lower bound 3, so `tau=phi=3`. A successful
switch here reroutes **inside** branches. Subdividing every edge uniformly
gives an infinite family with the same incompatibility and a 3-cycle
partition. We do **not** claim that every pair of common-terminal thetas can
be partitioned into three cycles; that stronger statement remains unproved
and is not needed for (6).

## 5. The lifted-nullity budget can be quadratically large

This family shows that the term in (6), and even its best possible choice of
whole branches and digon matching, need not be `O(n)`. It is essential to
read this as a lower bound on **the displayed certificate**, not on the
minimum number of actual pieces obtained by a more clever decomposition.

Let `h>=4`, `L=3^h`, `N=3L`, and `t=2 floor(N/200)`. Choose `t` distinct
nonzero linear forms `a_i` on `F_3^h`, one from each scalar-multiple class;
there are `(L-1)/2` choices, more than enough. Let `X,Y` each be a copy of
`{0,...,N-1}`. Enumerate `F_3^h` as `z_0,...,z_{L-1}` and put

\[
 f_i(3j+r)=a_i\cdot z_j+r\pmod3,\qquad
 S_{ia}=\{x:f_i(x)=a\},\quad a=0,1,2.
\]

Each `S_{ia}` has `L` elements, with consecutive sorted elements at distance
at most 5. For `i!=j`, all nine intersections have size exactly `N/9`:
subtracting the two equations gives one nonzero linear equation in `z_j`,
with `3^{h-1}` solutions, and then `r` is uniquely determined.

Let `b_i=10i+5`. For each `i,a`, list `S_{ia}` increasingly as
`x_1,...,x_L` and form the branch

```text
u, private_start(i,a), X[x1], Y[x1+b_i],
X[x2], Y[x2+b_i], ..., X[xL], Y[xL+b_i], private_end(i,a), v,
```

where `Y` indices are modulo `N`, and the six private vertices for each `i`
are all distinct. The three branches form a theta, and different thetas are
edge-disjoint. Indeed, their `X-Y` edge offsets belong to the disjoint
intervals `[10i,10i+5]`: the forward offsets are `b_i` and the backward
offsets are `b_i-(x_{j+1}-x_j)`. We have `10t<N`, so there is no modular
collision between those intervals.

The graph has `n=2N+6t+2=Theta(N)`, is even, and all branches have length
`ell=2L+3`. The three half-cycles per theta form an **optimal basic**
fractional partition of cost `3t/2`, by the same terminal-degree and
branch-determinant arguments as in Section 4. The endpoint graph `M` has `t`
parallel `uv` edges. Any matching of `s` non-forest labels into digons and
any branch choices incur

\[
 \sum_D X_D\ge sN/18,
\]

because each selected pair of branches shares at least `N/9` internal
`X`-vertices. If the other `t-s` labels are put in `F`, their singleton
penalty in (6) is `(t-s)(ell-1/2)`. Consequently **every** choice permitted by
this certificate satisfies

\[
 \sum_{i\in F}(\ell_i-\tfrac12)+\sum_D X_D
       \ge tN/18=\Omega(n^2).                                    \tag{13}
\]

Nevertheless `tau(G)=O(n)`. The graph induced by `X union Y` contains all
`t` perfect matchings of offsets `b_i`, so its minimum degree is at least
`t=Theta(N)`. The theorem of Conlon–Fox–Sudakov for fixed positive
minimum-degree density gives it an `O(N)`-piece partition; explicitly, for
`delta>=alpha |V|` the bound is `O(alpha^{-12}|V|)`. Add the `12t` edges
outside this core as singletons. This use of CFS is an external theorem,
not a claim of an explicit optimal decomposition; see
`/corpus/src/1310.0632/1310.0632.tex`, theorem `EGlargemin`.

Thus counting every repeated vertex of each chosen trail, or every unit of
its cycle-space nullity, cannot prove a uniform linear charge even for this
very structured optimal half-integral solution. The true minimal splitting
may be much smaller than `1+X_D`; (13) does not say that whole-branch pairing
itself necessarily creates quadratically many cycles.

## 6. Local transition defects versus actual global repair

### 6.1 An exact local pairing lemma

Assume here that an even graph has a cycle-only fractional partition in
which **every positive cycle has weight `1/2`**. Weight-1 cycles, if present,
can first be removed: they are edge-disjoint from all other positive pieces,
and their removal leaves an even graph. At a vertex `v` form a link
multigraph `L_v`: its vertices are the incident edge-ends of `G`, and every
supported cycle through `v` joins the two ends it uses. Since every graph
edge lies in exactly two half-cycles, `L_v` is a
loopless 2-regular multigraph, a disjoint union of cycles and possible
2-edge digons. Let `o_v` be the number of its odd components. Because
`d(v)` is even, `o_v` is even.

The minimum number of **unsupported** transitions in a perfect pairing of
all edge-ends at `v` is exactly

\[
                  \boxed{o_v/2.}                                  \tag{14}
\]

For the lower bound, an odd component must have a matching edge leaving it;
none of those is a supported link edge, and one such transition meets at most
two odd components. For equality, remove one end from each odd component,
match the rest along that component, and pair the removed ends in pairs;
match every even component internally. Choosing these pairings at all
vertices gives a partition into **closed trails**, not necessarily simple
cycles. For the Walecki family of Section 4, the two terminals each have
`t` odd link triangles, all other link components are digons, and the
explicit optimum has exactly `t` unsupported transitions in total.

### 6.2 A quadratic lower bound on actual transition changes

We now strengthen the fixed-support discrepancy obstruction of
`GlobalExchange184Research.md`, Section 4. Fix `k>=3` and a prime `p>=5`.
There is an even simple graph `Y` with `N=14kp` vertices and a specified
optimal basic half-cycle partition of cost `2p` such that:

* **every local odd-link defect is zero**;
* an actual partition into at most `14k(p-1)+p(k+2)<(47/42)N` cycles exists;
* for **every** actual partition into `P` cycles and singleton edges, if
  `b` is the number of transitions joining edges from two different layers
  of the prescribed construction, then
  \[
              \boxed{P+2b\ge kp^2.}                                \tag{15}
  \]

More quantitatively, (15) is `b >= N^2/(392k)-P/2`. Thus for fixed `k`, any
`P=O(N)` partition must have `b=Omega(N^2)`. Every such mixed transition is
outside the original support. In fact the best partition using only
support-allowed transitions has exactly
`p(kp+2)=Theta(N^2)` pieces. This remains true even though one may use new
cycles obtained by recombining the old supported transitions.

**Construction and proof.** Let `F=L(P)-z`, where `P` is Petersen and `z` is
one vertex of its line graph. `F` has 14 vertices, 26 edges, and four ports.
The finite port fact needed here is that `F` cannot be decomposed into two
edge-disjoint Hamilton paths whose endpoints are all four ports. Otherwise
reinsert `z` and close both paths through it, obtaining two Hamilton cycles
partitioning `L(P)`. This is impossible: color such a decomposition red and
blue. Each triangle corresponding to a vertex of `P` is mixed. The Petersen
edges whose line-graph vertices have red local degree 1 at both ends form a
2-factor, and its components correspond to red components. A single red
Hamilton cycle would therefore give a Hamilton cycle of `P`.

Make `R_k` by arranging `k` copies of `F` in a ring and joining their
corresponding two right and left ports. It is 4-regular on `14k` vertices.
The four explicit Hamilton paths in Section 3 of
`GlobalExchange184Research.md` give four Hamilton cycles of `R_k` which cover
each edge twice; the same note proves `tau(R_k)=k+2` and supplies such a
partition, one Hamilton cycle plus a complementary 2-factor. Its local
verifier independently checks the finite gadget.

Choose a proper 5-coloring `h` of `R_k`; it exists since its maximum degree
is 4. Over every base vertex take `p` sheets. Give the two connectors at one
interface voltage `c=1` in the clockwise direction and all other base edges
voltage 0. For each `t in F_p`, lift a directed base edge `a -> b` by

\[
   (a,x)\longmapsto (b,x+c(a,b)+t(h(b)-h(a))).                  \tag{16}
\]

Opposite orientations have opposite voltage. Since `h(b)-h(a)` is nonzero
modulo `p`, the `p` spanning layers `H_t` are edge-disjoint and their union
`Y` is the `p`-fold independent-set blow-up of `R_k`. Removing the gradient
term shows `H_t` is one ring `R_{kp}`. The four Hamilton supports of `R_k`
lift to four Hamilton supports of every `H_t`. Hence all `4p` lifts with
weight `1/2` are an optimal basic partition of `Y`: they cover every edge
exactly, their cost is `2p`, and the degree of `Y` is `4p`. At a vertex, the
four half-cycles of a layer give a 2-regular link on four edge-ends, either a
4-cycle or two digons. The full link is their disjoint union over `t`; all
odd-link counts are zero.

Every `H_t` has `kp` copies of `F`, and for a fixed layer their vertex sets
partition `V(Y)`. Mark a block of layer `t` if a transition at a vertex of
that block uses one edge of layer `t` and one edge of a different layer.
**Do not mark every layer's block at that vertex**: a mixed transition marks
at most two blocks, one for each of its two edge layers. Thus at most `2b`
blocks are marked.

An unmarked block must contain a whole partition piece in its 26 internal
layer-`t` edges. If not, every internal edge is covered by a crossing simple
cycle: no singleton can lie there, and the absence of layer-`t` mixing at its
vertices forces each traversal of layer-`t` internal edges to enter and leave
through one of the four layer-`t` port edges. There are at most two such
crossing cycles. A single cycle using all four ports has two vertex-disjoint
internal paths and covers at most `14-2=12` internal edges. If two cycles
use two ports each, each covers at most 13; covering all 26 requires two
edge-disjoint Hamilton paths, forbidden by the port fact. The conclusion
still holds if a crossing cycle changes layers **outside** the block.

There are `kp^2` blocks across all layers. Whole internal pieces assigned to
distinct blocks are distinct, since their layer-edge sets are disjoint.
Together with the `2b` marked-block bound this proves (15).

To see the stated global upper bound, each base edge blows up to `K_{p,p}`.
Keep offset 0, pair the other offsets `(1,2),(3,4),...`, and take one
`2p`-cycle per pair. The offset-0 residue is `p` disjoint copies of `R_k`,
each partitioned into `k+2` cycles. This yields the displayed
`14k(p-1)+p(k+2)` pieces.

Finally, a support-compatible transition never crosses layers, so any such
partition restricts to each `H_t` and has at least `p(kp+2)` pieces. Equality
holds by taking one supported Hamilton cycle and its 2-factor complement in
each layer: in a 4-vertex 2-regular local link, the two remaining edge-ends
after a supported transition are also a supported transition. This proves
the claimed exact restricted optimum. ∎

Equation (15) rules out an argument which spends one unit of an `O(n)`
potential for **each** changed transition. It does not rule out one global
move that changes `Omega(n^2)` transitions and creates only `O(n)` pieces.

## 7. `GF(2)` and monotone-invariant barriers

### 7.1 Sparse-overlap XOR rounding is already universal

The following equivalence explains why a tempting cycle-space identity alone
is not yet a rounding theorem. Consider the restricted input consisting of
`q` listed simple cycles on an ambient `N`-vertex simple graph, such that
all edges occur once or twice and the set of twice-occurring edges is an even
bipartite graph with `t` edges. The desired target is the symmetric difference
of the listed cycles. An assertion that every such input has a cycle/edge
partition of size `O(N+q+t)` is **equivalent in strength** to the ordinary
Erdős–Gallai conjecture.

The reverse implication is immediate by applying the conjecture to the XOR
graph. For the forward implication, let `H` be any even `n`-vertex graph.
Lovász's path-and-cycle decomposition theorem gives `c` simple cycles and
`p` nontrivial simple paths with `p+c<=n/2`. Give each path a fresh vertex
`w_i`, joined to its two distinct endpoints, and close the path to a simple
cycle. Let `F` be the graph of these `2p` added edges. At an old vertex the
number of path ends is even because `H` is even; each `w_i` has degree 2.
Therefore `F` is even and bipartite, and it decomposes into at most `p/2`
simple cycles, each of length at least 4.

List the `c` old cycles, the `p` closed paths, and a cycle partition of `F`.
Every old edge occurs once and every edge of `F` occurs twice, so the XOR is
exactly `H`. Moreover

\[
 N=n+p\le3n/2,\quad q\le c+3p/2\le3n/4,\quad t=2p\le n.       \tag{17}
\]

The putative sparse-overlap theorem would give `tau(H)=O(n)`, and the
spanning-forest parity reduction handles arbitrary graphs. This is a concrete
barrier even when the repeated edges form an `O(n)`-edge even bipartite set;
it is not a counterexample to arbitrary global switching. The listed cycles
are an XOR representation, **not** an exact fractional partition of `H`.

### 7.2 The monotone LP envelope is only rank

Define an invariant on the fixed vertex set by

\[
       M(G)=\max_{F\subseteq E(G)}\phi((V(G),F)).
\]

Pyber's bound gives `M(G)<=n-c(G)`. A spanning forest has no cycles, so its
fractional partition consists of exactly `n-c(G)` singleton edges. Hence

\[
                   \boxed{M(G)=n-c(G).}                           \tag{18}
\]

This monotone envelope remains unchanged whenever an edge deletion leaves
components unchanged. For odd `n`, a Walecki Hamilton factorization of `K_n`
allows `Theta(n)` whole cycles to be removed while the residual remains
connected, until the final factor. Thus a claim that this invariant drops by
one for each ordinary cycle removal is false. Bulk rank-charged moves remain
possible; (18) does not rule them out.

## 8. One orientable Euler trail can be quadratically far from simple cycles

For odd `m>=3`, let `G=K_{m,m,m}` on parts `a_i,b_i,c_i`, `i in Z_m`. The
Latin triangles

\[
             T_{ij}=(a_i,b_j,c_{i+j})
\]

partition its edges. Choose the Hamilton backbone
`a_i b_i c_i a_{i+1}` and let `B` be the union of triangles meeting it.
At most `3m` triangles belong to `B`, and `B` is connected and even. Take
one Euler tour of `B`; at the first visit to `a_i`, insert each remaining
triangle assigned to `a_i` as a contiguous detour. This gives **one**
orientable Euler circuit of all of `G` with at least `m^2-3m` detours.

Any partition into simple cycles and singleton edges loses at least one old
transition per detour. If either transition at the two non-`a_i` vertices is
lost, charge it to that triangle; these internal transitions are all distinct.
If both are retained, the three triangle edges must lie in one simple output
cycle, necessarily the triangle itself, so both old transitions at its base
`a_i` are lost. A lost base transition touches at most two detours, giving at
least one lost transition per remaining detour by double counting. Internal
and base transitions occur in different parts and cannot overlap. Thus

\[
           \#\{\text{old transitions lost}\}\ge m^2-3m.          \tag{19}
\]

Nevertheless `tau(G)=phi(G)=m`: for each `r in Z_m`, the edges

\[
              a_x\,b_{x+r}\,c_{x+2r}\,a_{x+1}
\]

as `x` ranges through `Z_m` form one Hamilton cycle, and the `m` cycles
partition all edges because 2 is invertible modulo odd `m`. The degree
`2m` gives the lower bound `m`. A second Hamilton factorization using
`a_{x-1}` instead of `a_{x+1}` gives a half-integral optimum when the
`2m` Hamilton cycles are all weighted `1/2`.

The Euler tour is not claimed to be selected by that particular fractional
support. It demonstrates the separate orientable-transition obstruction:
one closed trail is not one simple cycle, and an `O(n)` simple-cycle output
can require `Omega(n^2)` changes to an arbitrary starting transition system.

## 9. What remains open and verification

The odd-bundle theorem is a bona fide global exchange with an auxiliary
rank-contraction ledger. It does not yet give a uniform switch for general
fractional solutions: even optimal basic solutions need not be half-integral;
non-bipartite conflict components need not be path bundles; long parity
branches can be costly; and the natural lifted nullity can be quadratic.
The ring overlay proves an especially sharp further constraint: even with
zero local odd-link defects and an explicit linear output, individual
transition changes cannot be the units of a linearly bounded potential.
A successful theorem must allow bulk rerouting, or identify an invariant whose
large decrease pays for a move that handles many such changes at once.
Neither a proof of `tau <= A phi+Bn` nor a graph with superlinear `tau` is
obtained here.

The external inputs are explicitly limited to Pyber's cover bound, Lovász's
path-and-cycle partition theorem, and the fixed-linear-minimum-degree theorem
of Conlon–Fox–Sudakov used only in Section 5. All other infinite arguments
are given above; the prior Petersen-ring construction and its exact
`tau(R_k)` are proved in the cited local notes. The companion program uses
only Python's standard library and the local `Amplification184Verify.py`
gadget helper:

```sh
python3 Submission/GlobalFractionalSwitchVerify.py
```

It checks, with exact arithmetic and edge-by-edge partitions: the conflict
rank and lattice indices on all small labeled cases; the `K_5` thirds BFS;
the Petersen and evenified Petersen supports, 15,119 dual cycle constraints,
and the seven half-cycles; 120 generated bundle switches and their rank
ledgers; the Walecki and grid exchanges; all small local link pairings; coded
families with `h=4,5,6`; the Petersen gadget and ring overlays for
`p=5,11,17,29`; the Euler-transition examples; and one sparse-XOR padding
instance. These finite tests do not replace the infinite proofs above.
