# Independent work on Erdős 184: constructions, exact obstructions, and a gap

This note does **not** prove or disprove the full linear bound in `Spec.lean`.
It gives constructive proofs for a substantial class, and exact finite and
infinite counterexamples to several approaches that might otherwise look like
proofs. `Original184Verify.py` checks the displayed finite constructions and
performs exact exponential optimization on small examples; all the infinite
claims below have separate mathematical proofs. No change to `Spec.lean` is
needed.

Write `tau(G)` for the minimum number of simple cycles and singleton edges in
an edge partition of a finite simple graph. This is the ordinary interpretation
of the specification: a finite connected 2-regular graph is a simple cycle;
a one-edge piece can have extra isolated vertices, but those do not affect the
edge partition. The specification is equivalent to `tau(G) <= C |V(G)|` for
some absolute constant `C`: its eventual big-O bound supplies such a constant
for large orders, and the all-singleton partition handles the finitely many
smaller orders. The empty graph needs no pieces.

## 1. Parity reduction to even graphs

**Lemma 1.** Every finite graph `G` with `n` vertices and `c` components has a
set `S` of at most `n-c` edges such that `G-S` has only even degrees.

**Proof.** Let `T` be the odd-degree vertices. Each component has an even
number of vertices of `T`. Root a spanning tree of each component; put a tree
edge in `S` exactly when the subtree below it contains an odd number of
vertices of `T`. The parity of the selected edges at a vertex is its indicator
in `T`, including at the root because the entire tree contains an even number
of vertices of `T`. The selected edges belong to a spanning forest, so
`|S| <= n-c`. Subtracting them fixes all degree parities. ∎

Conversely, in a cycle-and-edge partition of an even graph, the singleton
edges themselves form an even graph. Repeatedly extracting a simple cycle
partitions them into at most one third as many cycle pieces. Thus any optimum
partition of an even graph contains no singleton edges. Consequently a linear
cycle-only bound for even graphs implies the specification with at most one
additional singleton per vertex, and the specification implies a linear
cycle-only bound for even graphs. This is a reduction, not a proof of either
bound.

For later lower bounds, if `s` singleton edges and `c` cycles partition an
`m`-edge graph, every cycle has at most `L` edges, and at least `t` singleton
edges are forced, then

\[
  s+c\ge t+\left\lceil\frac{m-t}{L}\right\rceil. \tag{1}
\]

Indeed `c >= ceil((m-s)/L)`, and the function
`s + ceil((m-s)/L)` is nondecreasing in integral `s`. In particular, if `U`
is an independent set of odd-degree vertices, then `t=|U|` is valid: each
vertex of `U` is incident to an odd, hence positive, number of singleton
edges, and each such edge meets at most one vertex of `U`.

## 2. A sharp-asymptotic linear theorem for all complete bipartite graphs

**Theorem 2.** For positive integers `a,b`,

\[
 \boxed{\tau(K_{a,b})\le \tfrac32(a+b-\gcd(a,b)).} \tag{2}
\]

Moreover, for every integer `q >= 1`,

\[
 \boxed{\tau(K_{a,qa})=\begin{cases}
 qa/2,&a\text{ even},\\
 q(3a-1)/2,&a\text{ odd}.
 \end{cases}} \tag{3}
\]

**Proof.** First consider `K_{s,s}`. Label both sides by `Z/sZ`, and let
`M_r` be the perfect matching `{A_i B_{i+r}: i in Z/sZ}`. These matchings
partition all edges. For each `j`, `M_{2j} union M_{2j+1}` is a Hamilton
cycle: traversing two alternating edges advances the `A`-index by one. If `s`
is odd, the one unpaired matching is made into `s` singleton edges. Thus
`K_{s,s}` has a partition into

\[
 g(s)=\lfloor s/2\rfloor+s\,\mathbf1_{s\text{ odd}}\le3s/2
\]

pieces. This also covers `s=1`.

For general `a,b`, write the Euclidean remainders as `r_0=max(a,b)`,
`r_1=min(a,b)`, `r_i=q_i r_{i+1}+r_{i+2}`, with final positive remainder
`r_t=gcd(a,b)` and `r_{t+1}=0`. At stage `i` partition the larger side of
`K_{r_i,r_{i+1}}` into `q_i` blocks of size `r_{i+1}` and one remainder
block. This partitions its edges into `q_i` square complete bipartite graphs
and a smaller complete bipartite graph. Applying the preceding construction
to each square gives at most

\[
 \tfrac32\sum_{i=0}^{t-1}q_i r_{i+1}
 =\tfrac32\sum_{i=0}^{t-1}(r_i-r_{i+2})
 =\tfrac32(a+b-\gcd(a,b))
\]

pieces, proving (2).

If `b=qa`, partition the `b`-side into `q` blocks of size `a`. This produces
the upper bounds in (3). For the even case every cycle has at most `2a` edges,
so at least `ab/(2a)=qa/2` pieces are necessary. For the odd case all `b`
vertices on the `b`-side have odd degree, and they form an independent set;
at least `b` singleton edges are necessary. Since each cycle has at most `2a`
edges, (1) gives at least
`b + (ab-b)/(2a) = q(3a-1)/2` pieces. This proves (3). ∎

Taking odd `a -> infinity` and `q=a` gives `n=a²+a` and
`tau(K_{a,a²})=(3a²-a)/2`, so **any** asymptotic uniform constant in the full
specification must be at least `3/2`. This is not a superlinear lower bound.

The Euclidean upper construction is not always optimal. For `K_{3,4}` with
sides `{0,1,2}` and `{3,4,5,6}`, the cycles `(0,3,1,4)` and `(1,5,2,6)`
and singleton edges `{2,3},{2,4},{0,5},{0,6}` form a six-piece partition. Formula (1)
with `m=12`, `t=4`, `L=6` proves six is optimal; the Euclidean construction
uses seven.

### 2.1. Equal-part multipartite graphs, with unboundedly many parts

**Theorem 2A.** If `G` is complete `k`-partite with every part of size `s`,
then `tau(G) <= 5ks/4`. If `k` and `s` are both odd, the exact value is
`tau(G)=s(k-1)/2`, attained by Hamilton cycles.

The construction is finite and explicit. First consider the `s`-fold blow-up
of a simple `k`-cycle, `k>=3`: replace each base vertex by an `s`-set and
each base edge by a `K_{s,s}`. Label the vertices in part `j` by `Z/sZ`.
For each `r in Z/sZ`, choose one matching of offset `o_j(r)` between part
`j` and part `j+1`. If every `r -> o_j(r)` is a permutation, the `s` factors
partition all blow-up edges. Each factor is 2-regular. After one trip around
the base cycle, the index advances by `D(r)=sum_j o_j(r)`; the factor has
exactly `gcd(s,D(r))` simple-cycle components.

* If `k` is even, take the offsets `r+1,-r,r,-r,...`. Each is a
  permutation and their sum is 1. All `s` factors are Hamilton cycles.
* If `k` is odd and `s` is odd, take `r,r,1-2r,r,-r,...`. Since 2 is
  invertible modulo `s`, every offset is a permutation, and again the sum is
  1. All `s` factors are Hamilton cycles.
* If `k` is odd and `s=2u` is even, take `r,r,gamma(r),r,-r,...`, where
  `gamma(r)=1-2r` for `0<=r<u` and `gamma(r)=2-2r` for `u<=r<2u`, modulo
  `s`. The first branch enumerates all odd residues and the second all even
  residues, so `gamma` is a permutation. The offset sum is 1 in the first
  `u` factors and 2 in the other `u`; thus there are `u+2u=3s/2` cycles.

To handle all pairs of parts, decompose `K_k` on the part labels. For odd
`k`, the Walecki construction in Section 3 gives `(k-1)/2` Hamilton cycles.
For even `k`, there are `(k-2)/2` Hamilton cycles plus a perfect matching;
this also follows explicitly from Walecki: write `k=2m`, take its cycles on
`infinity` and `Z/(2m-2)`, and let
`M'={{i,i+m-1}:0<=i<m-1}`. The endpoint sums of `M'` run through all residues
of one parity, so the Walecki sum calculation in Section 3 shows that each
cycle contains exactly one edge of `M'`. Replace that edge in each cycle by
a two-edge path through a new vertex. The uncovered edges are `M'` and the
edge joining the new vertex to `infinity`, a perfect matching. The case
`k=2` is just the matching.

Blow up every base Hamilton cycle as above, and handle each base matching
edge using the square construction `g(s)` of Section 2. For `n=ks`, the
resulting piece counts are bounded by

\[
 \begin{array}{c|c|c}
 &s\text{ odd}&s\text{ even}\\ \hline
 k\text{ odd}&s(k-1)/2&3s(k-1)/4\\
 k\text{ even}&(5ks-4s-k)/4&(3ks-4s)/4.
 \end{array}
\]

Every entry is at most `5n/4`; `k=1` is edgeless. When both `k,s` are odd,
the construction consists of `s(k-1)/2` Hamilton cycles, and the edge-count
bound proves this is optimal. ∎

For arbitrary part sizes but a fixed number `k` of parts, applying (2) to
each pair of parts also gives at most `3(k-1)n/2` pieces. Neither this nor
Theorem 2A handles arbitrary unequal parts with an unbounded number of parts.

## 3. Longest-cycle greedy is genuinely too weak

There is a general finite `O(n log n)` argument. If an `n`-vertex graph has
`q>n` edges, it has a cycle longer than `q/n`. To see this, repeatedly delete
vertices of current degree `<q/n`. Not all vertices can be deleted: the sum
of their deletion degrees would be less than `n(q/n)=q`. The remaining
nonempty graph has minimum degree `delta >= q/n > 1`. An endpoint of a longest
path has all its neighbors on the path; the furthest neighbor yields a cycle
of length at least `delta+1`. In the range
`2^j n < q <= 2^(j+1)n`, each longest-cycle removal deletes more than `2^j`
edges, so at most `n` removals exit that range. Stopping when at most `n`
edges remain and making them singletons gives

\[
 \tau(G)\le n\left(1+\left\lceil\log_2\max\{m/n,1\}\right\rceil\right)
\]

for `n>=1`, `m=|E(G)|`. This is weaker than the specification.

The logarithm cannot be removed merely by asserting that **every** sequence
of longest-cycle choices uses `O(n)` cycles, even for Eulerian complete graphs.

**Theorem 3 (adversarial longest-cycle choices).** Let `n=3^h`, `h>=1`.
There is a valid sequence of *globally longest* cycle removals in `K_n` which
ends with no edges and removes exactly `nh/3` cycles.

**Proof.** At a given level suppose the residual graph is a disjoint union of
complete graphs on blocks of size `3a`, with `a` a power of 3. Split each block
into three `a`-sets `A,B,C`, indexed by `Z/aZ`. For every `r in Z/aZ`, use the
cycle specified by the repeating steps

\[
 A_i\to B_{i+r}\to C_{i+2r}\to A_{i+3r+1}.
\]

Since `gcd(3r+1,a)=1`, this is one simple Hamilton cycle on the block. As `r`
varies, the `A-B`, `B-C`, and `C-A` edges have respective matching offsets
`r`, `r`, and `r+1`; hence these `a` cycles partition all cross-part edges.
The inside-part edges are untouched.

Throughout the level, every remaining edge lies in a `3a`-vertex block, so a
cycle of length `3a` is globally longest. After all cross edges are removed,
the residual graph is a disjoint union of cliques on the `a`-sets. Recursing
from block size `3^h` down to 3 gives `h` levels, each contributing
`(n/(3a))*a=n/3` cycles. The final residual graph is empty. ∎

For `K_9`, an explicit longest-first sequence is

```
0 3 6 1 4 7 2 5 8     0 4 8 1 5 6 2 3 7
0 5 7 1 3 8 2 4 6     0 1 2     3 4 5     6 7 8
```

where each row is closed back to its first vertex. The first three cycles are
Hamiltonian; the residue is exactly three triangles. Thus the algorithm uses
six cycles, while the optimum is four. The verifier also checks 27 cycles on
`K_27` and 108 on `K_81`, versus optima 13 and 40.

For completeness, here is a construction proving those complete-graph
optima. For `n=2m+1`, use vertices `infinity` and `Z/(2m)`. For each
`i=0,...,m-1` take

\[
 (\infty,i,i-1,i+1,i-2,i+2,\ldots,i-(m-1),i+(m-1),i-m,\infty).
\]

These are `m` Hamilton cycles. The edges at infinity are disjoint and
exhausted. Among finite vertices, the edges in cycle `i` have endpoint sums
`2i` or `2i-1` modulo `2m`; for each of those sums the displayed pairs are
exactly all non-loop unordered pairs with that sum. Thus all edges appear
once. The bound `|E(K_n)|/n=m` proves optimality.

## 4. Local switching and Eulerian splitting obstructions

### 4.1 Frozen pairwise cycle switches

Take the vertices of `K_{3^h}` to be the points of `F_3^h`. Every affine line
has three points and defines a triangle. Every pair of points is on a unique
line, so the triangles partition all edges; there are `n(n-1)/6` of them.
Distinct lines meet in at most one vertex. Hence the union of any two of these
triangles is either disconnected or a figure-eight, and its only simple
cycles are the two original triangles. No replacement of at most two pieces
by a different collection of at most two cycle/edge pieces is possible.

Thus a non-increasing, pairwise edge-preserving cycle-switching search can be
stuck at `Theta(n²)` pieces even though the same `K_n` has `(n-1)/2` Hamilton
cycles. For `K_9` the frozen partition has 12 triangles and the optimum is 4.
This says nothing against switches involving three or more pieces or a
carefully chosen global decomposition.

The same example is an Eulerian vertex-splitting obstruction. Pair incident
edges at each vertex according to the triangles, then split each vertex into
one degree-two clone per pair. The result has `n(n-1)/6` disjoint cycle
components. The original vertex count alone does not linearly bound the number
of components of an **arbitrary** pairing. More generally, splitting every
nonisolated vertex of an even graph of `m` edges into degree-two clones
produces exactly `m` clones, because the number at `v` is `deg(v)/2`.
Different pairings can give radically different numbers of components, and
components of a general pairing may project to nonsimple closed trails.

### 4.2 A sharp two-path switching lemma

**Lemma 4.** Let `P,Q` be edge-disjoint simple paths with the same distinct
endpoints, and let `t=|V(P) intersection V(Q)|`. Their union is even and can
be partitioned into at most `t-1` simple cycles. This bound is sharp for every
`t>=2`.

**Proof.** Evenness gives a simple-cycle decomposition. No cycle can use only
edges of `P`, or only edges of `Q`, since a path is acyclic. Following a cycle
therefore switches between the two paths at at least two distinct common
vertices. The two common endpoints have degree 2 in the union and the other
`t-2` common vertices have degree 4. For `r` cycles, their incidences with
common vertices consequently satisfy
`4r <= 2+2+4(t-2)=4(t-1)`, proving `r<=t-1`.

For sharpness, take `k=t-1` four-cycles in a chain, with consecutive
four-cycles sharing exactly one junction vertex. One path follows one
2-edge side of every four-cycle and the other follows the opposite 2-edge
sides. They have the same endpoints and `k+1` common vertices, and every
simple cycle of their union is one of the `k` four-cycles. Thus `k` pieces
are necessary and sufficient. ∎

In particular, two paths in a Lovász-type path/cycle decomposition cannot in
general be replaced by `O(1)` cycles merely because their endpoints agree:
for `k=3`, two such paths need three cycle/edge pieces, and the required
number grows with `k`. An additive `O(n)` allowance is not excluded.

There is also a useful multi-path reduction. Suppose an even graph `H` is the
union of edge-disjoint simple paths `P_1,...,P_p`. Put
`d(v)=|{i:v in P_i}|` and `Q=sum_v binom(d(v),2)`. Then `H` has a
simple-cycle partition into at most `Q` cycles. Indeed, every cycle uses
edges of at least two paths and therefore contains at least two vertices in
`W={v:d(v)>=2}`. For any cycle decomposition into `r` cycles,

\[
 4r\le\sum_{v\in W}\deg_H(v)
    \le 2\sum_{v\in W}d(v)
    \le 4\sum_v\binom{d(v)}2=4Q.
\]

For an even graph already partitioned into `c` cycles and paths, the union of
its paths is even, so it can be repartitioned into at most `c+Q` cycles. Thus
finding such a decomposition with `c+Q=O(n)` would be sufficient. In fact,
`sum_i |E(P_i)| = sum_v d(v)-p <= n+Q-p`, since
`d <= 1+binom(d,2)` for every nonnegative integer `d`. Thus this strong
condition already makes the path edges `O(n)`, so singletonizing them would
also work; it is not an independent proof of the conjecture. Moreover, the
number of pieces in Lovász's theorem alone does **not** control `Q`, even on
an even graph:

* Let `p` be even and put `n=2p+2`. The `p` Walecki Hamilton cycles of
  `K_{2p+1}` from Section 3, after deleting the vertex infinity, give `p`
  edge-disjoint Hamilton paths on the remaining `2p` vertices. Their `2p`
  endpoints are all distinct, because the edges at infinity were partitioned.
* Add two new vertices `u,v`; for every one of the paths, join `u` to its
  first endpoint and `v` to its last endpoint. This gives `p` edge-disjoint
  Hamilton `u-v` paths on the same `n` vertices. The union is even: each old
  vertex has degree `2p`, and `u,v` have degree `p`.
* There are only `p<=n/2` paths, but every vertex lies on every path, so
  `Q=n binom(p,2)=Theta(n³)`. The verifier checks concrete instances.

This is a counterexample to bounding the overlap of an **arbitrary**
Lovász-sized decomposition; it does not exclude choosing a better one.

### 4.3 Two Hamilton cycles, only one repeated edge, but many pieces

**Theorem 5.** For every `k>=1` there is a simple graph `G_k` on `5k+1`
vertices that is the union of two Hamilton cycles sharing exactly one edge,
but

\[
 \boxed{\tau(G_k)=2k+1.} \tag{4}
\]

**Construction.** For each `i=1,...,k`, let a six-vertex block `B_i` have
ports `u_{i-1},u_i` and internal vertices `a_i,b_i,c_i,d_i`. Its internal
vertices form a `K_4`; additionally `u_{i-1}` is joined to `a_i,b_i`, and
`u_i` is joined to `c_i,d_i`. Consecutive blocks meet only at their shared
port. Add the shortcut `e=u_0u_k`; it is not an edge of any block.

In each block the two edge-disjoint spanning port-to-port paths are

```
u_{i-1} a_i b_i c_i d_i u_i
u_{i-1} b_i d_i a_i c_i u_i.
```

Concatenating the first paths and adding `e` gives a Hamilton cycle; doing the
same with the second paths gives another. The paths partition every block's
10 edges, so the Hamilton cycles cover `G_k` and intersect only in `e`.

For the upper bound in (4), use the singleton `e`, and inside each block use
the two edge-disjoint cycles

```
u_{i-1} a_i c_i u_i d_i b_i u_{i-1}    and    a_i b_i c_i d_i a_i.
```

For the lower bound, remove `e`: the block junctions are cut vertices, so
every remaining simple cycle lies in one block. If `e` is a singleton, each
block's 10 edges need at least two further pieces, because a cycle in that
block has at most six edges. If `e` lies in a cycle `C`, then `C-e` traverses
each block as a simple path from its left to right port. Each port has two
block-edges and the path uses exactly one, leaving one unused edge at each
port. No remaining simple cycle can use either of those edges: within its
block that port has residual degree one, and any remaining cycle is confined
to one block. The two edges are distinct because the ports are nonadjacent.
They are therefore at least two singleton pieces per block, in addition to
`C`. Both cases give at least `2k+1` pieces. ∎

This explicitly falsifies a bound on partition size depending only on the
number of covering Hamilton cycles and the number of duplicated edges: here
those two parameters are 2 and 1, but the optimum tends to infinity. It does
not disprove the conjecture: `(2k+1)/(5k+1)` is bounded. The verifier
independently enumerates all cycles and solves the exact partition DP for
`k=1,2`, and also `k=3` with `--slow`.

## 5. Maximal representative assignments can leave a dense graph

**Theorem 6.** Fix a positive integer `t`. For every `n>12t-6`, `K_n` has an
edge-disjoint packing of exactly `tn` triangles, with every cycle assigned a
representative vertex on it and every vertex assigned exactly `t` cycles. The
uncovered graph is `(n-1-6t)`-regular, with

\[
 \frac{n(n-1-6t)}2
\]

edges. Thus the packing is maximum-cardinality and inclusion-maximal subject
to capacity `t` representatives per vertex, yet its residue is `Theta(n²)`
for fixed `t` and growing `n`.

**Proof.** Work in `Z/nZ`. For `j=0,...,t-1`, put
`a_j=3j+1`, `b_j=3j+2`, and for every `i` take the triangle

\[
 C_{i,j}=(i,\ i+a_j,\ i+a_j+b_j),
\]

represented by `i`. Its three undirected edge differences are
`a_j`, `b_j`, `a_j+b_j=6j+3`. These `3t` positive differences are all
specified by different residues modulo 3 or different values, and all are
strictly less than `n/2`. For such a difference `d`, the `n` edges
`{i,i+d}` are distinct. Hence all `tn` triangles are edge-disjoint, and
their edges are precisely the `3t` complete difference classes. Every vertex
is incident to two edges in each class, so deleting them leaves degree
`n-1-6t` and the claimed edge count. Every vertex represents exactly `t`
triangles. Since total representative capacity is `tn`, no further cycle can
be added even after reassigning all representatives. ∎

Already for `n=9,t=1`, the nine triangles `(i,i+1,i+3)` leave the Hamilton
cycle `(0,4,8,3,7,2,6,1,5)`. Thus neither a maximal packing nor even a
maximum-*cardinality* packing under such a representative constraint need
leave a forest or `O(n)` edges. This does not rule out exchanging previously
chosen cycles to obtain a better packing.

## 6. Why a biclique-local proof cannot extend Theorem 2 directly

**Lemma 7.** If complete bipartite graphs with nonempty sides
`(A_i,B_i)` cover `K_n`, then

\[
 \sum_i(|A_i|+|B_i|)\ge n\log_2 n. \tag{5}
\]

**Proof.** Independently for each biclique, randomly delete one of its two
sides, each with probability `1/2`. At most one vertex survives: every pair
of vertices is separated by some biclique covering their edge. If vertex `v`
is in `d(v)` bicliques, it survives with probability `2^{-d(v)}`. Hence
`sum_v 2^{-d(v)} <= 1`. The arithmetic-geometric mean inequality gives
`n 2^{-(sum_v d(v))/n} <= 1`, proving (5). ∎

If the bicliques form an **edge partition**, independently decomposing each
one cannot beat `Omega(n log n)` pieces, even if each individual decomposition
is optimal. Indeed a `K_{a,b}` needs at least `max(a,b)/2 >= (a+b)/4` pieces,
by its edge count and maximum cycle length. Summing and using (5) gives
at least `n log_2(n)/4` pieces. For `n=2^h`, recursively splitting each block
in half gives an edge partition into balanced bicliques with total weight
exactly `nh`; using the square construction in Section 2 separately yields
exactly `n(h+1)/4` pieces. Thus this localization barrier is tight up to an
additive `O(n)` term, even for a complete graph whose actual optimum is
linear: use the `(n-2)/2` Walecki cycles of `K_{n-1}` and the `n-1` edges
incident to the remaining vertex as singletons. Combining edges from different
bicliques in the same cycle is essential for escaping the barrier.

## 7. What remains

The exact specification requires one absolute linear bound for *all* finite
simple graphs. Theorems 2 and 2A prove it for complete bipartite graphs and
for equal-part complete multipartite graphs, respectively, but do not extend
to arbitrary graphs. Theorem 3 rules out
an arbitrary longest-cycle tie-breaking argument, Theorems 5–6 and Lemma 4
exhibit concrete switching/assignment losses, and Lemma 7 rules out a purely
biclique-local strategy. None of these gives a superlinear lower-bound family
for `tau`, and no general `O(n)` construction has been established here.

Run `python3 Submission/Original184Verify.py` for the standard-library finite
checks, or add `--slow` for the 16-vertex exact optimization.
