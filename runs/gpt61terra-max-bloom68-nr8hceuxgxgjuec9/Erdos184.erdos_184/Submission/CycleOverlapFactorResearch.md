# Erdős–Gallai: sparse fibers, overlap factorizations, and twisted dense pieces

## Status

Write `tau(G)` for the minimum number of **edge-disjoint** simple cycles and singleton edges partitioning the edges of a finite simple graph `G`. The target in `Spec.lean` is the existence of an absolute `C` with `tau(G) <= C |V(G)|` for every such graph.

**No universal proof or counterexample is obtained.** In particular, the proposed fixed-fraction clearing lemma for arbitrary graphs is not proved here, and nothing below fills the `sorry` in the specification. The results are restricted-class proofs, an explicit overlap construction, and obstacles to extending them. `Spec.lean` was not edited.

The non-elementary inputs are:

* CFS14: for fixed `0 < epsilon < 1 <= gamma`, every `(epsilon,gamma)`-sparse graph, meaning `e(U) <= gamma |U|^(2-epsilon)` for every vertex set `U`, has a cycle-and-edge partition of size `O_{epsilon,gamma}(n)`; graphs of fixed linear minimum degree have one of size `O(n)`. See `/corpus/src/1310.0632/1310.0632.tex:212-234` and `:41-45`.
* The classical **product-of-cycles theorem**: the Cartesian product of any finite number `s >= 1` of simple cycles has a Hamilton decomposition, necessarily into `s` cycles. It is explicitly stated in `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:58-64` and also in `/corpus/src/1905.10114/1905.10114.tex:109-111`. We use this theorem only for products of individual cycles, **not** the more general Bermond conjecture on products of arbitrary Hamilton-decomposable graphs.
* Walecki's decomposition of a complete graph into Hamilton cycles, with one perfect matching when the order is even; see `/corpus/src/1907.08479/arxiv-submission.tex:11` and `/corpus/src/1709.09463/ErdeLehnerPitz_HamiltonDecompositions_Final.tex:28`.

The elementary arguments, including the twisted-torus construction, are given below. The results are not asserted to be new to the literature.

## 1. Sparse fibers tensorize, even when the fibers vary

### Theorem 1: dimension-free CFS sparsity

Let `X_1,...,X_r` be arbitrary finite sets. Let `G` have vertex set **any subset** of their Cartesian product, and suppose every edge changes exactly one coordinate. For every `i` and every assignment of the other coordinates, let the graph on that `i`-fiber be `(epsilon,gamma)`-sparse, with the **same** constants `0 < epsilon < 1 <= gamma`. The fiber graphs may depend arbitrarily on the other coordinates; they need not arise from fixed Cartesian factors.

Put `q = 1-epsilon`. Then for every nonempty `U subset V(G)`, with `t = |U|`,

\[
 e_G(U)\le {\gamma\over 1-2^{-q}}\,t\,(t^q-1)
 \le {\gamma\over 1-2^{-q}}\,t^{1+q}. \tag{1}
\]

Thus `G`, and every graph obtained by arbitrary vertex **and edge** deletions from `G`, is `(epsilon, gamma/(1-2^{-q}))`-sparse. By CFS each such subgraph `H` has `tau(H) <= b_{epsilon,gamma}|V(H)|`, with a constant independent of the number and sizes of the coordinates. The bound uses the number of vertices of `H`, not the order of the ambient grid.

**Proof.** The `t=1` case is trivial. For `t>1`, choose `X=(X_1,...,X_r)` uniformly from `U`. Write `s_i(X)` for the number of elements of `U` with all coordinates except `i` equal to those of `X`. Conditioning on `X_{-i}`, the `i`th coordinate is uniform in a fiber of size `s_i`, so, with natural-log entropy,

\[
 \mathbb E\log s_i=H(X_i\mid X_{-i}),\qquad
 \sum_i\mathbb E\log s_i\le H(X)=\log t. \tag{2}
\]

The inequality follows from the chain rule and the fact that conditioning on all other coordinates gives no more entropy than conditioning on the preceding coordinates alone.

A fiber of size `s >= 2` contains at most `gamma s^(1+q)` edges, and a fiber of size one contains none. Hence its average **half-degree** is at most

\[
 {e(\text{fiber})\over s}
 \le {\gamma\over1-2^{-q}}(s^q-1).
\]

The function `(s^q-1)/log s` is increasing for `s>1`, because with `x=log s` its derivative has sign that of `e^(qx)(qx-1)+1 >= 0`. Therefore, for `1 <= s <= t`,

\[
 s^q-1\le {t^q-1\over\log t}\log s.
\]

Sum the fiber contributions, with the uniform distribution on `U`, and use (2):

\[
 e_G(U)=t\sum_i\mathbb E\!\left[{e(U\text{ in the }i\text{-fiber})\over s_i}\right]
 \le {\gamma t\over1-2^{-q}}{t^q-1\over\log t}
      \sum_i\mathbb E\log s_i,
\]

which is (1). In particular, the theorem applies to all subgraphs of `G_1 square ... square G_r` if the factors share fixed CFS sparsity parameters. It also applies to irregular, independently varying fiber graphs, not only to a product.

The constant must depend on `q`. Every factor `C_3` is `(1-q,1)`-sparse, but `C_3 square C_3` has 18 edges on 9 vertices, so for `q=0.01` it is **not** `(0.99,1)`-sparse. More generally `C_3^square r` has `n=3^r` and `rn` edges, so the least possible output `gamma` is at least `sup_r r 3^(-rq) = Omega(1/q)` as `q` tends to zero. Thus silently retaining the original `gamma` is invalid.

### An arboricity envelope

If every fiber satisfies the stronger uniform condition `e(W) <= a(|W|-1)` for all nonempty `W`, then

\[
 e_G(U)\le {a\over 2}|U|\log_2 |U|. \tag{3}
\]

Indeed, `(1-1/s)/log s` decreases for `s >= 2` and is at most `1/(2 log 2)`; apply (2) as above. Hence (3) is bounded by `gamma' |U|^(3/2)` with `gamma' = max(1,a/(e log 2))`. For forest fibers `a=1`, (3) is sharp on the full hypercube. This covers, for example, products of bounded-arboricity graphs, whose total degree and arboricity can grow without bound with the number of factors. Uniform sparsity is hereditary even though the product need not have bounded degree.

A one-step consequence is immediate: CFS gives a `b n`-piece decomposition. Remove its cycles. The residual has at most `b n` edges, so for an integer `B >= 4b`, at most `n/2` vertices have residual degree greater than `B`. If the sparse-fiber graph is Eulerian, its singleton-edge remainder has even degrees and can itself be decomposed into at most as many cycles as it has edges; hence at most `b n` cycles clear **all** vertices. These are clearing properties **within this class**, not a universal clearing lemma.

## 2. Amortizing products of overlapping 2-factors

### Theorem 2: an anchor factor gives all-vertex clearing

For each of finitely many factors `G_i` on `n_i >= 1` vertices, suppose its edge set is partitioned into `t_i` spanning 2-factors `F_{i,1},...,F_{i,t_i}` and, optionally, one perfect matching `M_i`. The 2-factors need not be connected and the graphs and orders may vary. Let `n=product_i n_i`. An empty factor makes the product edgeless and is trivial. If some `t_i > 0`, choose an anchor `a` with `t_a=max_i t_i`, let `c_{a,j}` be the number of cycle components of `F_{a,j}`, and put

\[
 A={1\over n_a}\sum_{j=1}^{t_a}c_{a,j}.
\]

If all `t_i=0`, take `A=0`. Then the product has at most `(A+1/4)n` edge-disjoint cycles whose removal leaves maximum degree at most one. Consequently

\[
 \tau(G_1\square\cdots\square G_r)\le (A+3/4)n. \tag{4}
\]

**Proof: 2-factor edges.** At level `j`, make all factors with `t_i >= j` active. Write `s_j` for their number and `c_{i,j}` for the number of components of `F_{i,j}`. Fix the inactive coordinates and choose one cycle component from each active 2-factor. The resulting edge-disjoint cell is a Cartesian product of `s_j` cycles and has a Hamilton decomposition into `s_j` cycles. Each product edge belonging to a 2-factor occurs in exactly one such level and cell.

The exact level cost is

\[
 n\,s_j\prod_{i:t_i\ge j}{c_{i,j}\over n_i}. \tag{5}
\]

For every active factor, `c_{i,j}/n_i <= 1/3`. The anchor is active on every level, and `s <= 3^(s-1)` for `s >= 1`. Thus (5) is at most `n c_{a,j}/n_a`; all levels cost at most `A n` cycles. This is the crucial accounting: factor supports can overlap at every vertex, but the cycles join their edges rather than charging each support separately.

**Proof: matching edges.** Suppose `h` factors have an optional perfect matching. Holding the other coordinates and the matching pairs fixed gives disjoint copies of the hypercube `Q_h`.

* For even `h >= 2`, `Q_h` is the product of `h/2` copies of `C_4`, hence has `h/2` Hamilton cycles. Over all cubes this costs `n h/2^(h+1) <= n/4` cycles.
* For odd `h`, leave one entire matching direction unremoved; it is a perfect matching on the product and has `n/2` edges. The other directions form `Q_{h-1}` cells, which cost `n(h-1)/2^h <= n/4` cycles. For `h=1` this cycle cost is zero.

When `h=0` there is no matching part. The edge sets in all these constructions are disjoint. This proves the cycle bound and maximum-degree-one residual; listing the latter's at most `n/2` edges individually gives (4).

### Consequences and tests of accounting

1. For arbitrary complete-graph orders `k_i >= 2`, Walecki supplies `(k_i-1)/2` Hamilton 2-factors for odd `k_i`, or `(k_i-2)/2` Hamilton 2-factors and a perfect matching for even `k_i`. Thus the anchor has `A=t_a/k_a < 1/2`, and **every full Hamming graph** `square_i K_{k_i}` can be cleared to maximum degree one using fewer than `3n/4` cycles, with `tau < 5n/4`. The `K_2`-only case is covered by the cube construction. This statement is about the full product, not arbitrary subgraphs of it.

2. For odd `k` and any `r`, `K_k^square r` actually has a Hamilton decomposition into exactly `r(k-1)/2` cycles. At each of the `(k-1)/2` levels all `r` factors are Hamilton cycles, so the whole level is a product of `r` cycles and has `r` spanning cycles. This number is optimal even among cycle-and-edge decompositions: every vertex has degree `r(k-1)`, and any one piece contributes degree at most two at that vertex. In the original example `r=k-1`, this is `(k-1)^2/2` cycles, much smaller than `n=k^(k-1)`. The argument works for all odd `k`, not only primes.

3. Merely pairing coordinates can itself lose an unbounded factor. For even `r`, decompose `K_3^square r` separately in `r/2` coordinate pairs. Each `C_3 square C_3` cell needs two Hamilton cycles, giving `r n/9` cycles, which exceeds `n` for even `r >= 10`. Combining **all** `r` directions at once gives only `r` spanning cycles. This is a failure of that accounting scheme, not a graph lower bound.

4. The proof covers unequal `t_i`: the maximum-`t_i` anchor remains active at every level. There is no unproved assumption that a product of arbitrary Hamilton-decomposable graphs is itself Hamilton-decomposable.

### A global sparse-plus-dense product class

This yields a genuine hybrid partition, beyond an exact Cartesian product. Split a full product vertex set into sparse coordinates `S` and dense coordinates `D`. Allow all `S`-direction edges to vary arbitrarily with the other coordinates, requiring only the uniform sparse-fiber hypothesis of Theorem 1. For each fixed assignment to `S`, require the `D`-direction graph to be a full Cartesian product whose factors meet Theorem 2 with anchor parameter `A <= M`, for the same constant `M`; these factor graphs may vary with the `S` assignment. Then

\[
 \tau(G)\le (b_{\epsilon,\gamma}+M+3/4)|V(G)|. \tag{5a}
\]

Indeed, the graph of `S`-direction edges is sparse by Theorem 1, even with all `D` coordinates included as frozen labels. CFS decomposes it in `b_{epsilon,gamma} n` pieces. For every fixed `S` assignment, Theorem 2 decomposes the `D`-direction edges in at most `(M+3/4)` times the number of vertices of that dense fiber. These fibers are vertex-disjoint from each other, although their vertices overlap the support of the sparse-direction graph, and the two edge families are disjoint. Summing gives (5a). One may also use the twisted cells of Section 3 in place of a dense product when their stated cycle bound is uniform. This is a valid global structural partition for the specified class; no representation of an arbitrary graph in this class is claimed.

### Why arbitrary edge deletion is the hard bridge

A uniformly hereditary version of the Hamming conclusion is **equivalent to the original problem**. Let `F` be an arbitrary `k`-vertex graph with `k >= 3` and let `r(k) >= 2`, for instance `r=k-1`. Put a copy of `F` on every line in the first coordinate of `K_k^square r`, and delete all other-coordinate edges. Orders `k < 3` are trivially bounded. The resulting graph is the disjoint union of `k^(r-1)` copies of `F`, so

\[
 \tau(H)=k^{r-1}\tau(F),\qquad |V(H)|=k^r.
\]

A uniform linear theorem for **all** such subgraphs would give `tau(F) <= Ck`; conversely the original conjecture implies it. The exact product factorization cannot simply be declared deletion-robust.

At the smallest scale, deleting one edge of `C_L` changes a one-cycle partition into the path `P_L`, whose `L-1` edges are all bridges and hence all singleton pieces. Thus an estimate of the form `tau(cell-F) <= O(number of original cycles + |F|)` already fails for a single cycle. This does not disprove a more sophisticated robust theorem with other reservoir edges, but it rules out a naive per-deletion repair charge.

## 3. Dense, Hamilton-decomposable fibers with no mixed 4-cycles

This family tests the product and local-switch hypotheses while still allowing an explicit global `O(n)` clearing in the same parameter range as the original Hamming example.

### Construction and obstruction

Let `k` be a positive multiple of 8, `m=k/2`, `d=k/4`, and `h=d/2=k/8`. The coordinate alphabet is `A={0,1} x Z_m`. Define two edge-disjoint `d`-regular bipartite graphs `B_0,B_1` on `A` by

\[
 (0,b)\sim_{B_p}(1,b+pd+s),\qquad 0\le s<d,\quad p\in\{0,1\}, \tag{6}
\]

with arithmetic modulo `m`. Their union is `K_{m,m}`. For every `ell=0,...,h-1`, shifts `s=2ell,2ell+1` form one Hamilton cycle of length `k`; these `h` cycles partition `B_p`. In particular both `B_p` are connected and have minimum degree `k/4` on `k` vertices.

On `A^r`, join two vertices differing only in coordinate `i` whenever that coordinate edge lies in `B_{p_i}`, with

\[
 p_i=\sum_{j>i} a_j\pmod 2, \tag{7}
\]

where `(a_j,b_j)` is the `j`th coordinate. Denote this graph by `T(k,r)`; it has `n=k^r`, degree `rd`, and `nrk/8` edges. Every coordinate fiber is an actual connected, linear-minimum-degree graph, indeed Hamilton-decomposable.

Nevertheless it has **no 4-cycle using two distinct coordinate directions**. If `i<j`, any `j`-edge flips `a_j`, hence flips `p_i`; the same `i`-edge cannot exist on both sides because `B_0` and `B_1` are edge-disjoint. A simple 4-cycle in a Hamming grid either uses one direction throughout or is such a mixed rectangle. Consequently every 4-cycle of `T(k,r)` lies in one coordinate line.

For `r>=2`, the graph is connected: change one coordinate at a time along its connected `B_p` fiber. It is also Cartesian-prime. If it were a product of two connected nontrivial graphs, any two incident edges belonging to different product factors would lie in a product square and hence have the same original coordinate direction. But at every vertex there is an edge in a second original direction; pairing it with one of those factor edges forces a forbidden mixed square. Thus the exact Cartesian factorization of Section 2 is genuinely unavailable here.

No mixed square does **not** mean no mixed cycle. Fix `i<j`. A two-edge `j`-path with distinct endpoints has the same `a_j` at its ends. The same `i`-edge is present at both ends, and the `j`-fiber is independent of coordinate `i`; two copies of the path and the two `i`-edges form a mixed 6-cycle.

The previous fixed-density support obstruction persists. The ambient Hamming graph obeys

\[
 e(U)\le {k-1\over2}|U|\log_k|U|. \tag{8}
\]

This follows from the fiber entropy proof: a fiber of size `s` has average degree `s-1 <= (k-1) log_k s`. For any fixed piece density `beta>0`, (8) implies that every `beta`-dense subgraph has order at most `C_beta k`: for `t=kx >= k`, density forces `2 beta x <= 1+log_2 x`, bounding `x`. Hence it has at most `(C_beta k/2)` edges per support vertex.

If a remainder is `(epsilon,gamma)`-sparse for fixed parameters, then in each coordinate line it has at most `gamma k^(2-epsilon) < k^2/16` edges for large `k`, while the line has `k^2/8` edges. Thus dense pieces must cover at least half of the `nrk/8` edges, forcing their total support order to be `Omega_beta(rn)`. Taking `r=k-1` defeats `O(n)` total support. In addition, no cell that is a product of cycles in two or more **original coordinate directions** exists, since it would contain a mixed square. This refutes the naive product-cell certificate for these prescribed directions; it does not rule out other cells, switches, or the conjecture.

### Explicit non-rectangular factorization

Despite these obstructions, `T(k,r)` has an edge partition into

\[
 {r-(r\bmod2)\over 8k}n + {r\bmod2\over8}n \tag{9}
\]

simple cycles. In particular, if `r=k-1`, the cost is `(k-1)n/(4k) < n/4` cycles and the residual is empty. Thus all vertices are cleared in one step, although separate line decompositions would use `r n/8` cycles and no mixed 4-cycle exists.

For the proof pair directions `i<j` and fix all other coordinates. At a common factor level `ell`, the `j`-fiber Hamilton cycle is the same for every `i`-coordinate, because `p_j` is independent of `i`. Traverse it as `y=0,...,k-1` so that `a_j=y mod 2`. The `i`-fiber at row `y` is then the `ell`th Hamilton cycle of `B_{c xor (y mod 2)}`, where `c` depends only on the fixed coordinates.

Label the `i`-coordinate `(a,b)` by

\[
 x=2(b-2\ell a)-a\pmod k.
\]

The `B_0` factor is the cycle with steps `+-1`, and the `B_1` factor has steps `+-(1+k/2)`. The cell therefore has vertical column cycles and horizontal Hamilton cycles alternating between those two step sizes.

Set `z_{-1}=0` and, modulo `k`,

\[
 z_y=z_{y-1}+1+{k\over2}(c\mathbin{\mathrm{xor}}(y\bmod2)).
\]

Two consecutive increments sum to `2+k/2`. Since `k` is a multiple of 8, `gcd(k,2+k/2)=2`; the sequence `z_0,...,z_{k-1}` visits every residue once and ends at `z_{-1}`. In horizontal row `y`, remove the edge `z_{y-1}z_y` from the row Hamilton cycle and instead use the vertical edge at column `z_y` from row `y` to row `y+1`. The long row paths and those vertical links form one spanning cycle. The complementary edges form a second spanning cycle: each column cycle has exactly one link removed, and the row edges `z_{y-1}z_y` join the resulting column paths in one cycle through all columns. Hence this **twisted** `k x k` cell partitions into two Hamilton cycles without a mixed square.

There are `n/k^2` cells per coordinate pair and level, `h=k/8` levels, and two cycles per cell. An unpaired direction, if any, uses `h n/k=n/8` line cycles. This gives (9), with every edge occurring once. The bound is uniform for `r <= c k` with fixed `c`; the displayed construction by itself is not a uniform `O(n)` bound for arbitrary `r/k`.

### Prescribed Hamilton factors need not admit this switch

The one-gap-per-row/one-link-per-column construction above cannot simply be asserted for arbitrary independently varying Hamilton factors, even when the **full** row and column fibers are complete graphs. For every `k >= 4`, there are Hamilton cycles `H_y` on each row `y` and `V_x` on each column `x` for which the following operation is impossible: remove one edge from every `H_y`, remove one edge from every `V_x`, swap those `2k` edges, and obtain two Hamilton cycles. Indeed, almost every independent uniform choice of these `2k` cycles has no such switch as `k` tends to infinity.

**Reduction to a transition-compatible Hamilton cycle.** Identify the `k^2` grid vertices with the edges of the incidence graph `K_{k,k}` whose two vertex classes index rows and columns. Suppose the exchange produces spanning 2-regular graphs. The endpoints of the `k` removed row edges must equal the endpoints of the `k` removed column edges, because each vertex loses and gains the same number of edges. These `2k` grid vertices form a 2-regular spanning subgraph of the incidence graph. Its row transitions are adjacent pairs in the respective `H_y`, and its column transitions are adjacent pairs in the respective `V_x`. The two exchanged graphs are Hamilton cycles exactly when this incidence 2-factor is a single Hamilton cycle: deleting one edge from a row or column cycle leaves a path, and the incidence cycle joins all these paths in one circuit.

**Deterministic counterexample for every `k >= 4`.** Put `m=floor(k/2)` and write `A=(0,1,...,k-1)` for the standard Hamilton cycle. Let `B` be the Hamilton cycle listing the even labels in order followed by the odd labels in order. The unordered pairs at distance `m` along `A` and along `B` are disjoint. For even `k=2m`, these are respectively `{i,i+m}` and `{2i,2i+1}` for `0<=i<m`; for odd `k=2m+1`, `B` advances by two modulo `k`, so the pair offsets are respectively `+-m` and `+-1`. The sets are disjoint since `m>=2`.

Assign `H_y=A` for every row, `V_x=A` for `0<=x<m`, and `V_x=B` for `m<=x<k`. In any compatible incidence Hamilton cycle, the column labels in cyclic order must themselves follow `A`: each row transition uses an `A` edge and every column occurs once. Therefore the column transitions consist of one contiguous block of `m` edges from `A` and one of `k-m` edges from `B`. The row vertices along the first block form a simple `m`-edge path in `A`; those along the other form a simple `(k-m)`-edge path in `B` with the same two endpoints. Both endpoint pairs have distance `m` in their respective cycles, a contradiction. This proves the construction for all `k>=4` without probability or computation.

**Even a one-column snake can have a linearly fragmented complement.** In the same construction for odd `k=2m+1>=7`, consider *any* Hamilton cycle formed by taking all but one edge of each column cycle and adding exactly one horizontal edge between each consecutive pair of columns. Such a cycle is a single snake through the `k` column paths. Its complementary 2-factor necessarily has at least `(k+1)/8` untouched row cycles as separate components. Thus keeping such a snake and then decomposing the complement can cost `Omega(k)` cycles in just one `k x k` cell, not `O(1)`.

To prove this, let `z_x` be the row of the horizontal link between columns `x` and `x+1`. The deleted edge in column `x` joins `z_{x-1}` to `z_x`. These labels form a closed walk with `m` steps of size `+-1` (the `A` columns), then `m+1` steps of size `+-2` (the `B` columns). Write their signed step totals as `a,b`, respectively. Then `|a|<=m`, `|b|<=m+1`, and `a+2b` is a multiple of `2m+1`. The endpoints of the two blocks are distinct: equality forces `a=0` since `|a|<k`, and then `b=0` since `k` is odd and `|b|<k`; but the block lengths have opposite parity.

An `L`-step walk with signed total `d` on a cycle visits at most `(L+|d|)/2+1` vertices: lifting to integers, the range is at most the larger of the numbers of positive and negative steps. Consequently, since the two block-walks share two distinct endpoints, the number `v` of rows used by horizontal links satisfies `v <= (2m+1+|a|+|b|)/2`. Also `a+2b` is `0` or `+- (2m+1)`. In the zero case, `|a|+|b|<=3m/2`. In the positive case, `b=(2m+1-a)/2>0` and `-1<=a<=m`; if `a>=0` the sum is at most `(3m+1)/2`, and if `a<0` it is at most `m+2 <= (3m+1)/2`. The negative case is symmetric. Thus

\[
 v\le {7m+3\over4},\qquad k-v\ge {m+1\over4}={k+1\over8}.
\]

Every unvisited row retains all its horizontal edges in the complement and meets none of the deleted column edges, hence is a separate cycle component. Such snakes actually exist: for even `m` choose signed totals `(a,b)=(2,-1)`, and for odd `m` choose `(3,m-1)`; the respective numbers of `+` and `-` steps are feasible and the resulting walk closes. This is a lower bound for the **restricted snake-and-complement method**, not for the optimum decomposition of the cell.

**Typicality of the obstruction.** There are `k!(k-1)!/2` Hamilton cycles in `K_{k,k}`. For any fixed one, at each of its `2k` incidence vertices the two selected neighbors are adjacent in an independent uniform Hamilton cycle with probability `2/(k-1)`. Thus the expected number of compatible incidence Hamilton cycles is

\[
 E_k={k!(k-1)!\over2}\left({2\over k-1}\right)^{2k}. \tag{9a}
\]

Here `E_6 = 7077888/9765625 < 1`, and

\[
 {E_{k+1}\over E_k}
 =4{(k+1)\over k}(1-1/k)^{2k}
 <4(1+1/k)e^{-2}<1\quad(k\ge6).
\]

Stirling's formula gives `E_k ~ pi e^2 (4/e^2)^k`; the first-moment bound therefore proves the almost-sure assertion. By Walecki and relabeling, each chosen `H_y` and `V_x` can be extended to a Hamilton-cycle decomposition, plus a perfect matching if `k` is even, of its full `K_k` fiber. The full graph is just `K_k square K_k` and has a short decomposition using a *coherent* choice of factors. Hence this is an obstruction to synchronizing **prescribed** fiber factors by this particular switch, not a counterexample to decomposition or to the conjecture.

The verifier checks the deterministic distance obstruction for many sizes and exhausts the compatible incidence cycles in small cases. It also gives an independently chosen `k=6` instance: all 43,200 incidence Hamilton cycles fail, while two explicitly verified Hamilton cycles nevertheless partition the selected 4-regular factor graph. Thus more elaborate switches can succeed even when this especially economical transversal switch cannot.

## 4. Dense fibers supply short mixed switches, but short cycles cannot clear

There is a general local mixing lemma behind the example. Consider **any** graph on a full `k x k` grid whose edges lie in rows or columns and whose actual row and column graphs all have minimum degree at least `alpha k`, for fixed `0<alpha<1`. It contains a simple cycle using both directions, of length at most `ceil(24 alpha^(-5))`. If `k >= 4 alpha^(-3)`, one can use length less than `12/alpha`.

**Proof.** Form a bipartite incidence graph whose left nodes are connected components of row graphs, whose right nodes are connected components of column graphs, and whose edges are the grid vertices. It is simple because a row component and a column component intersect in at most one vertex. Each component has at least `alpha k+1` vertices, so this incidence graph has minimum degree at least `alpha k+1`, at most `k/alpha` nodes on each side, and no isolated component.

If `k >= 4 alpha^(-3)` and the incidence graph had no 4-cycle, the second-neighborhood argument from a left node would give at least `1+d(d-1) > k/alpha` left nodes, where `d >= alpha k+1`; contradiction. For smaller `k`, minimum degree at least two still gives a cycle, of length at most the total number `2k/alpha` of incidence nodes.

A component has diameter less than `3/alpha`: along a geodesic, the closed neighborhoods of vertices at positions `0,3,6,...` are disjoint, and each contains at least `alpha k+1` vertices. Lift a shortest incidence cycle by paths inside its successive components. A shortest cycle is chordless, and two components from opposite sides meet in at most one vertex; hence the lifted paths intersect only at the intended endpoints and form a simple mixed cycle. The stated length bounds follow.

This survives deletion of at most `alpha k/2` edges at each vertex in each direction, by applying the lemma with `alpha/2`. It does not imply a global routing reservoir. For even `k`, split the first-coordinate alphabet into equal sets `A,B`; make every column a `K_k`, and make each row the disjoint union `K_A union K_B` plus one fixed `A`-to-`B` edge. All row and column fibers are connected and have minimum degree at least `k/2-1`, and the whole graph has diameter at most four. Nevertheless the balanced cut `(A x [k], B x [k])` has only `k=sqrt(n)` edges, so it cannot route `Omega(n)` edge-disjoint paths across it. If the extra row edge is retained in only one row, it is a global bridge, while the same minimum-degree condition remains true (some row fibers are then disconnected). These are not Erdős–Gallai counterexamples: the two sides are full Hamming products `K_{k/2} square K_k`, and the crossing edges may be singletons.

Such local mixing is useful as a potential **switch reservoir**, but it does not prove the desired cycle count: if a graph has minimum degree `D>B` and cycles all have length at most `L`, then clearing even `theta n` vertices to residual degree at most `B` needs at least

\[
 {\theta n(D-B)\over2L}
\]

cycles. In `T(k,k-1)`, `D=k(k-1)/4` tends to infinity. Thus a bounded-length-cycle packing cannot provide a uniform `Cn` one-step clearing; short mixed cycles would have to join long cycles rather than serve as all the final pieces.

## 5. A valid CFS/dense/overlap certificate and the remaining gap

The following condition is sufficient, but is **not** shown to hold for all graphs. Suppose an `n`-vertex graph admits an edge partition into:

1. a fixed-parameter `(epsilon,gamma)`-sparse remainder `R` (for instance, a sparse-fiber graph from Theorem 1);
2. actual subgraphs `D_i` of minimum degree at least `alpha |V(D_i)|`, with `sum_i |V(D_i)| <= A n`; and
3. edge-disjoint factorization cells with a total explicit cycle-decomposition cost at most `B n`, e.g. products of cycles charged by their number of active factors, or the twisted-torus cells above charged two apiece.

Supports may overlap arbitrarily, but the **edge sets** must form a partition. CFS gives `b_{epsilon,gamma} n` pieces for `R` and `K_alpha sum_i |V(D_i)|` for the dense pieces, so

\[
 \tau(G)\le (b_{epsilon,gamma}+K_\alpha A+B)n. \tag{10}
\]

The same partition gives a fixed-fraction clearing step: keep all cycles, and let `S` be the singleton-edge remainder. It has at most `(b_{epsilon,gamma}+K_alpha A)n` edges, so a suitable fixed degree threshold leaves at most `n/2` high-degree vertices. The support requirement on the `D_i` **alone** cannot be made universal, by Section 3 and the original Hamming example; the unproved issue is whether some genuinely different collection of cells and cross-overlap switches always supplies such a certificate with uniform constants.

For context, the desired universal clearing statement is exactly as hard as the target. If every `n`-vertex graph has at most `Cn` edge-disjoint cycles leaving at most `rho n` vertices of degree greater than a fixed `B`, with `rho<1`, make the edges incident to the low-degree vertices singletons and recurse on the remaining vertices. The total cost is at most `(B+C/(1-rho))n`. Conversely, a universal `an`-piece partition has at most `an` singleton edges, so choosing `B` large compared with `a` yields the clearing statement with, e.g., `rho=1/2`. Neither the `n^1.9`-edge residual from CFS nor the local mixed-cycle lemma supplies this uniform vertexwise statement.

For an explicit test of the edge-count gap, let `n=p` be an odd prime. The `(p-1)/2` difference cycles of `K_p` are Hamilton cycles. Retain `q=floor(p^0.9/2)` of them and remove the rest, using fewer than `p/2` cycles. The residual is `2q`-regular with `pq <= p^1.9/2` edges, yet **every** vertex has residual degree tending to infinity. This particular choice of cycles is poor, not a counterexample to clearing: removing the remaining `q` cycles also clears the whole graph.

An all-vertex strengthening is actually false: in the star `K_{1,m}` no cycle can be removed and the hub retains degree `m`. Likewise a disjoint union of such stars shows that one cannot require a positive fraction of the *initially high-degree vertices* to be cleared. The fraction in the viable clearing assertion must be measured against all vertices, or otherwise allow forest obstructions.

For Eulerian graphs the obstruction disappears, but the task does not become formally weaker: a uniform linear cycles-only theorem for Eulerian graphs is equivalent to the original target. One direction is the singleton-parity conversion used above. In the other direction, greedily remove cycles from an arbitrary graph until a forest remains. The union of removed edges is Eulerian; decomposing it into `O(n)` cycles and listing the at most `n-1` forest edges gives an `O(n)` partition of the original graph.

## Verification

Run, from `/workspace/leanproject`:

```text
python Submission/CycleOverlapFactorVerify.py
```

The standard-library-only script checks all 4,095 subsets of a grid with irregular variable sparse fibers, all 65,535 subsets of `Q_4`, and the failure of retaining `gamma=1` for `C_3 square C_3`. It independently verifies finite Hamilton certificates, an anchor product with disconnected 2-factors, a mixed-parity Hamming product with a matching residual, and a sparse-plus-dense hybrid with varying dense fibers. It constructs and checks every edge in the twisted decompositions for `(k,r)=(8,2),(8,3),(8,4),(16,2),(16,3),(24,2)`, including the absence of mixed 4-cycles and the predicted cycle counts. It also checks all 6,561 choices of perfect-matching row/column fibers on a `4 x 4` grid and lifts a mixed 6-cycle through the incidence construction. It checks the deterministic switch construction's disjoint distance sets for `4<=k<=200`, exhausts its incidence cycles for `k=4,5,6`, and exhausts all 43,200 candidate transversal switches for separately chosen `K_6` fiber factors; alternative two-Hamilton-cycle partitions are verified in the displayed small cases. For the snake obstruction it exhausts all closed sign walks for odd `k=7,9,...,17` and checks actual Hamilton snakes and their complementary components through `k=21`. It checks both dense-fiber routing-cut variants for `k=4,6,8,12` (including fiber connectivity, minimum degree, cut size, diameter, and the bridge). It checks the one-edge deletion barrier, the edge-count obstruction for primes `11,31,101`, and the star obstruction on three sizes. These finite tests do not replace the proofs or the cited infinite product-of-cycles theorem.
