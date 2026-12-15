# Erdős 184: unrestricted parity mixing and a near-twin obstruction

## Status

**No disproof was found.** In particular, no family is shown to have an unbounded ratio of the minimum number of edge-disjoint cycles and singleton edges to its number of vertices. `Submission/Spec.lean` was not edited. All results below concern literal edge partitions into **simple** cycles and individual edges, and allow arbitrary global mixing. They are paper proofs, not Lean proofs.

Write `tau(G)` for the minimum number of pieces, and let `n=|V(G)|`. The investigation gives:

1. A quantitative necessary condition for a counterfamily: its minimum total neighborhood discrepancy over *all* pairings of vertices must be `omega(n)`. Equivalently, it must have superlinear edge-edit distance from every graph with paired twins. This is an unrestricted upper bound, not a lower bound based on a chosen partition.
2. A recursive half-graph construction for which the exact cost of respecting the natural dyadic factors is `Theta(n log n)`, but an explicit, globally mixed simple-cycle/edge partition has at most `5n/4-3` pieces. Its actual optimum has a separate linear lower bound.
3. A parity calculation in which `t` edge-disjoint odd bipartite gadgets force `Theta(t^3)` singletons/cycles if treated separately, but their union has an exact optimum `Theta(t^2)`. The odd singleton requirements cancel at shared vertices.
4. An even, increasingly vertex-connected control family with unbounded codegree and unbounded optimal pairing discrepancy, but fewer than `3n/4` cycles in an explicit unrestricted partition. Thus the necessary condition, even combined with high codegree and high connectivity, is not sufficient.

The only external theorem needed for item 1 is Lovász's proved partition into at most `floor(m/2)` simple paths and cycles on `m` vertices. The elementary two-clone lifts are given below. Walecki's proved Hamilton decomposition of an odd complete graph is used for item 4. No conjectural decomposition result is assumed.

## 1. A global discrepancy bound

For distinct vertices define

\[
 d(u,v)=\bigl|(N(u)\triangle N(v))\setminus\{u,v\}\bigr|.
\]

For a pairing `M` of all but at most one vertex, let `D(M)=sum_{uv in M} d(u,v)` and `D_*(G)=min_M D(M)`. Then

\[
 \boxed{\quad\tau(G)\le 2n+\tfrac32D_*(G).\quad}                 \tag{1}
\]

If `n` is even, the stronger `tau(G)<=n+3D_*(G)/2` holds. If `n` is odd, the more precise bound for a particular pairing is `n-1+deg(w)+3D(M)/2`, where `w` is its unmatched vertex.

### Proof of the paired-twin lift

First, if an `N=2m`-vertex simple graph has pairs of vertices that are twins outside their own pair, it can be partitioned into at most `N/2+t` cycles and singletons, where `t<=m` is the number of edges internal to the pairs. Remove those `t` edges as singletons. Between distinct pairs, the twin property makes all four cross edges present or all absent, so the rest is the independent two-clone blowup of a simple graph `Q` on `m` vertices. By Lovász, `Q` partitions into at most `floor(m/2)` paths and cycles. The blowup of each path or cycle partitions into at most two simple cycles. Hence the lift uses at most `2 floor(m/2)<=N/2` cycles.

For completeness, here are the lifts. Write the two clones of a base vertex `i` as `i_0,i_1`. For a path `0,1,...,L`, `L>=2`, take the simple cycle

\[
 0_0,1_0,\ldots,L_0,(L-1)_1,\ldots,1_1.
\]

Its complement in the path blowup is another simple cycle: the two remaining clone strands cross at each interior interface and are joined at their ends through `0_1` and `L_1`. When `L=1`, the lift is one 4-cycle. For a base cycle `0,1,...,L-1`, `L>=3`, take

\[
 0_0,1_0,0_1,(L-1)_0,(L-2)_0,\ldots,2_0,
 1_1,2_1,\ldots,(L-1)_1.
\]

Its complement is also one simple cycle: two alternating strands between bags `2` and `L-1` are joined at one end through `1_0` and at the other through `0_0,1_1,0_1`. These formulas include `L=3`. Different base pieces have disjoint lifted edges. This proves the lift.

### Proof of (1)

Fix a pairing `M`, and temporarily remove all edges incident to its at most one unmatched vertex. For two distinct pairs, inspect their `2 x 2` cross-adjacency block. A block is *mixed* if it has both a zero and a one. A mixed block has at most three edges. Its four entries are arranged on a square; since a nonconstant 0/1 labeling of a square has at least two unequal adjacent pairs, it contributes at least two to `D(M)`: horizontal differences are discrepancies of the first pair, and vertical differences those of the second pair. These contributions for different blocks are disjoint. Therefore all edges in mixed blocks can be made singletons at cost at most `3D(M)/2`.

Every remaining cross block is empty or complete, so the matched-vertex graph now has paired twins. Use the preceding lift, and count its internal pair edges as singletons. Its total cost is at most the number of matched vertices. The unmatched vertex contributes at most `n-1` singletons. This gives the displayed bounds. Notice that no cycle is required to respect the original mixed blocks or any purported gadget partition.

### Edit-distance and ordered-graph consequences

Let `e_tw(G)` be the minimum number of edge additions/deletions needed to obtain a graph whose vertices can be paired as true or false twins, except that one vertex may be unpaired. For any fixed pairing, making a `2 x 2` block constant costs between one-half and one times the discrepancy it contributes; for a pair versus an unmatched vertex the same statement holds. The internal pair edge is unrestricted. Consequently

\[
 \tfrac12D_*(G)\le e_{\rm tw}(G)\le D_*(G),\qquad
 \boxed{\tau(G)\le2n+3e_{\rm tw}(G).}                             \tag{2}
\]

Alternatively, one edge edit changes the discrepancy of at most two paired vertices by one, so `D_*` is 2-Lipschitz under edge edits. In particular, deleting or adding `O(n)` arbitrary edges to any paired-twin graph still leaves an `O(n)` partition; this is proved by rebuilding the paired blocks, **not** by assuming `tau` is monotone under edge deletion.

If a family satisfies `tau(G_t)/n_t -> infinity`, (1) forces

\[
 D_*(G_t)/n_t\to\infty,\qquad e_{\rm tw}(G_t)/n_t\to\infty.    \tag{3}
\]

Thus every near-twin pairing must have superlinear total symmetric difference; it is not enough to exhibit one badly chosen pairing.

For a vertex order `v_1,...,v_n`, suppose every open neighborhood is a union of at most `k` intervals in that order. Pair consecutive vertices, leaving the last vertex unpaired when `n` is odd. Each row of the adjacency matrix has at most `2k` changes between consecutive positions, so the sum of discrepancies of these pairs is at most `2kn`. Equation (1) gives

\[
 \tau(G)\le(3k+2)n.                                               \tag{4}
\]

For example, every biconvex bipartite graph admits such an order with `k=1`: order the two sides consecutively using their respective convex orders. Consequently it and any `O(n)`-edge perturbation have a linear partition. This includes all Ferrers/chain graphs; no bound on the number of different neighborhood sizes is needed.

### Another global obstruction: sparse quotients with arbitrarily unequal bags

Let `F` be any simple graph and replace each vertex `v` by an independent bag of `s_v>=1` vertices, with all edges between bags for each edge of `F`. Write `n=sum_v s_v` and

\[
 W(F,s)=\sum_{uv\in E(F)}\min(s_u,s_v).
\]

Then the blowup has the unrestricted bound

\[
 \boxed{\tau(G)\le\tfrac32\bigl(n+W(F,s)\bigr).}                  \tag{4a}
\]

To prove this, orient each quotient edge towards the larger bag, breaking ties arbitrarily. For each head `v`, all its assigned interfaces together form a single complete bipartite graph between its `s_v` vertices and the union of its assigned neighbor bags. These bicliques partition the actual edges, even though their vertices overlap. The Euclidean square construction gives `tau(K_{a,b}) <= 3(a+b-gcd(a,b))/2 <= 3(a+b)/2`: a square of even side `r` uses `r/2` Hamilton cycles, while a square of odd side `r` uses `(r-1)/2` such cycles and `r` singletons. Summing the biclique costs charges each head bag at most once, and charges exactly the smaller bag on each quotient edge. This proves (4a).

In particular, if every nonempty `S subset V(F)` has `e(F[S])<=a(|S|-1)`, then layer-cake summation gives

\[
 W(F,s)=\sum_{j\ge1}e(F[\{v:s_v\ge j\}])
 \le a(n-\max_v s_v),
\]

and therefore `tau(G)<=3(a+1)n/2`. For a forest quotient this is at most `3n`. The quotient can have unbounded maximum degree, and bag sizes can be odd, unbounded, and on arbitrarily different scales. If bags are instead allowed to be either cliques or independent sets, add at most `n` pieces by Walecki inside the clique bags. Thus a sparse-quotient recursive candidate cannot amplify its ratio merely by uneven cloning or by summing its separately processed interfaces.

## 2. A recursive candidate that is defeated by global mixing

Let `s=2^h`, `h>=2`, and let `H_s` have vertices `A_1,...,A_s,B_1,...,B_s` with `A_i B_j` an edge exactly when `j<=i`. Put `n=2s`. Recursively split the common index interval into two halves. At each node the cross rectangle from the upper `A` half to the lower `B` half is a biclique `K_{r,r}`, and the two diagonal subproblems are smaller half graphs. These rectangles and the final diagonal edges partition the graph's edges.

At each of the first `h-1` levels there are `2^j` squares of even side `r=s/2^{j+1}`. Each has exact optimum `r/2`: it has `r^2` edges, each cycle has length at most `2r`, and pairing consecutive perfect matchings gives `r/2` Hamilton cycles. The last rectangle level consists of `s/2` single edges, and the final diagonal consists of `s` single edges. Thus the exact cost **under the restriction that no piece mix factors** is

\[
 \frac{(h-1)s}{4}+\frac{3s}{2}=\Theta(n\log n).                \tag{5}
\]

This is not a lower bound on `tau(H_s)`. Here is an actual global partition. More generally take `s=2r`, `r>=2`. Pair `A_{2i-1},A_{2i}` and separately `B_{2j-1},B_{2j}`. The cross block is complete for `i>j`, empty for `i<j`, and has exactly three edges for `i=j`. Make the `3r` diagonal-block edges singletons. The remainder is the two-clone blowup of the *strict* half graph `Q_r` with edges `a_i b_j` exactly for `i>j`.

There is an explicit path partition of `Q_r` into `r-1` paths. Put

\[
 D_t=\{a_i b_j:i>j,\ i+j=t\},\qquad
 P_k=D_{2k+1}\cup D_{2k+2},\quad 1\le k\le r-1.
\]

The two consecutive antidiagonals form one path: following alternating edges increases `i` by one, and the permitted indices form an interval. The paths partition all sums `3,...,2r-1`; the last path is one edge and every earlier path has at least two edges. Apply the explicit path lifts from Section 1. This gives `2r-3` simple cycles, so

\[
 \boxed{\tau(H_{2r})\le 5r-3=\tfrac54n-3.}                     \tag{6}
\]

In particular the logarithmic factor in (5) vanishes without imposing any constraint on the final cycles. The generic discrepancy obstruction is sharp on its own terms here: the displayed pairing has `D=s`; every pair of distinct half-graph vertices has discrepancy at least one, so `D_*(H_s)=s=n/2`.

There is also a genuine, but only linear, **unrestricted parity lower bound**. Write `z` for the number of singletons and `c` for the number of cycles. There are `s` odd-degree vertices. The leaves `A_1,B_s` force the singleton edges `A_1B_1,A_sB_s`. Their neighbors `B_1,A_s` have even degree, so their singleton degrees `y,x` respectively are positive even numbers and hence at least two. Counting singleton incidences gives `2z>=s+x+y`. Each cycle uses at most two edges at each hub, so `c>=(s-x)/2` and `c>=(s-y)/2`. Therefore

\[
 z+c\ge s+{x+y\over4}\ge s+1,\qquad
 \boxed{\tau(H_s)\ge s+1={n\over2}+1.}                            \tag{7}
\]

This argument applies to every partition, including cycles mixing any number of dyadic factors. The minimum number of singletons alone is exactly `s/2+2`: the previous incidence count proves the lower bound, and it is attained by the edge set

\[
 \{A_1B_1,A_sB_s,A_sB_1\}\cup
 \{A_{2i-1}B_{2i-2}:2\le i\le s/2\}.
\]

Its boundary is precisely the odd-degree vertex set; the even remainder admits a simple-cycle partition. Independently, a cycle avoids the two leaves and has at most `2(s-1)` edges. The edge and singleton counts therefore give the additional length bound

\[
 \tau(H_s)\ge {s\over2}+2+
  \left\lceil {s^2-4\over4(s-1)}\right\rceil.
\]

Neither linear lower bound establishes a superlinear family.

## 3. Parity at shared separators is not additive

Let `t>=2` be even, `q=t^2`, `a=3q+1`, and take `t` disjoint three-vertex sets `B_i` sharing one `a`-vertex set `A`. Each isolated interface is `K_{a,3}`. All `a` vertices of `A` have odd degree there, forcing at least `a` singletons; every cycle has length at most six. Therefore each interface costs at least `a+ceil(a/3)=4q+2`.

This is exact. Give the three `B_i` vertices labels 0,1,2. Split `A` into groups of sizes `q+1,q-1,q+1`; for each vertex in group `j`, make its edge to label `j` a singleton. The other edges of one vertex from each group form a 6-cycle. Use `q-1` such cycles, leaving two vertices in each of the first and third groups; their remaining edges form two 4-cycles. This gives `a+(q-1)+2=4q+2` pieces.

However, the union is `K_{a,3t}`. Its `3t` vertices on the smaller side all have odd degree, so at least `3t` singletons are needed, and every cycle has at most `6t` edges. Conversely, `a=3t*t+1`: split `A` into `t` sets of `3t` vertices plus one extra vertex, decompose each even `K_{3t,3t}` into `3t/2` Hamilton cycles, and use the extra vertex's edges as singletons. The lower and upper bounds agree:

\[
 \boxed{\tau(K_{3t^2+1,3t})=\tfrac32t^2+3t,\quad
 \sum_i\tau(K_{3t^2+1,3})=4t^3+2t.}                           \tag{8}
\]

The common graph has `3t^2+3t+1` vertices. The individual odd-degree constraints at `A` cannot be summed: in the full graph those degrees are `3t`, which is even. This is an exact parity-mixing obstruction to the lower-bound strategy, not a counterexample.

## 4. High codegree and discrepancy still do not force hardness

Let `d>=4` be even, `s=d+1`, and let `X_d=Q_d square K_s`. Its order is `N=s 2^d` and every degree is `d+s-1=2d`, so it is even. Two vertices in one clique fiber have exactly `s-2=d-1` common neighbors; two vertices in distinct fibers have at most two. Hence maximum codegree is `d-1`. For every pair `u,v`,

\[
 d(u,v)=2(2d-|N(u)\cap N(v)|-\mathbf 1_{uv\in E})\ge2d,
\]

so `D_*(X_d)>=dN`. Pair the first `s-1` vertices within each clique fiber, and pair the one remaining vertex per fiber with the same color in the fiber obtained by toggling cube coordinates 1 and 2. These are genuine disjoint pairs and yield `D_*(X_d)<(d+1)N`. Thus the discrepancy and codegree both diverge.

The graph is at least `d`-vertex-connected: each fixed-color layer is a `d`-connected cube, and after fewer than `d` deletions all these layers remain connected and some cube fiber has no deleted vertices, linking all layers through its clique. Cube `d`-connectivity follows by induction on the two `(d-1)`-cube layers and their matching.

Nevertheless `X_d` has an explicit cycle-only partition of fewer than `3N/4` cycles. Walecki partitions each odd clique `K_s` into `(s-1)/2` Hamilton cycles. Each `Q_d` layer has a partition into `2^d/4` simple cycles of length `2d`, as follows. For every even-parity `x`, form the path which starts at `x` and flips coordinates `1,...,d-1` in that order. All edges of those directions occur exactly once among the paths. Pair `P_x` with `P_{x+1^d}`; `d` is even, and the two paths lie in opposite last-coordinate layers. Their two endpoints are joined crosswise by the unused coordinate-`d` edges, making one simple `2d`-cycle. These cycles partition all cube edges. The total in `X_d` is

\[
 2^d\frac{s-1}{2}+s\frac{2^d}{4}
 =\left(\frac34-\frac1{2s}\right)N<\frac34N.                    \tag{9}
\]

This family meets the new necessary condition, the previously known high-codegree requirement, and increasing connectivity, yet is linearly decomposable. These conditions are obstacles, not a construction of a disproof.

## 5. Verification and remaining gap

`python3 Submission/SeparatorParity184IndependentVerify.py` checks the sixteen possible mixed blocks, the elementary clone lifts, exact edge partitions and parity in the star construction, the dyadic factor identity and the actual mixed half-graph partition, and the cube/clique control. It also checks 96 actual paired-block partitions and the discrepancy/edit identities, and 80 explicit unequal-bag quotient partitions (40 with forest quotients). These finite checks do not prove the infinite statements, which are established above.

The missing ingredient for a genuine disproof is an unrestricted mechanism that forces `omega(n)` *distinct* cycles/singletons after all such global mixing. Neither dyadic factor optima, parity at overlapping gadget boundaries, nor large near-twin discrepancy supplies it. `Spec.lean` remains unchanged.
