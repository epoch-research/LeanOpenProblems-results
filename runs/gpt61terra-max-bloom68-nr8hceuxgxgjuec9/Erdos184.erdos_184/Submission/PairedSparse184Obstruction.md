# A private-neighbor obstruction to paired-twin/sparse support decompositions

## Status and exact scope

`Submission/Spec.lean` is unchanged. **This is not a counterexample to Erdős 184.** It disproves a particular proposed route to the conjecture. In fact, the obstructing graphs below themselves have linear cycle/edge partitions, by the known CFS theorem for graphs with minimum degree a fixed fraction of their order.

Fix constants `d,K >= 0` and `epsilon > 0`. For a graph `H` on a declared support `S`, a *paired piece* means that `S` can be paired except for at most one vertex and that, for some such pairing `M`,

\[
 D(H,M)=\sum_{xy\in M}\left|(N_H(x)\triangle N_H(y))\setminus\{x,y\}\right|\le d|S|. \tag{1}
\]

A *sparse piece* will mean only the much weaker **whole-support** condition

\[
 |E(H)|\le K|S|^{2-\epsilon}. \tag{2}
\]

Thus every CFS `(epsilon,K)`-locally sparse piece is included, but (2) is not enough to invoke CFS. All pieces below must be actual subgraphs of the graph being covered. Their supports may overlap, their edges may overlap, and the number of pieces is unrestricted. Let `L` be the sum of their support sizes, counting multiplicity.

**Theorem 1.** Put `gamma=min(epsilon,1)`. For every fixed `0 < delta < gamma`, with probability tending to 1 as `n -> infinity`, `G(n,1/2)` has the following property: **every edge cover** by paired or sparse pieces with the fixed parameters above has

\[
 L\ge (\gamma-\delta)n\log_2 n. \tag{3}
\]

In particular, for any fixed `A,d,K,epsilon`, some graph admits no such cover with `L <= A n`. This rules out edge partitions with a linear total support budget even when the number of pieces is unbounded, their supports and edge sets overlap arbitrarily, and all scales are mixed globally. It therefore also rules out a bounded number of such pieces. The bound even allows the paired pieces to have an *aggregate* discrepancy budget `sum D <= d L`, without an individual bound.

The conclusion is strengthened in Section 3 to allow exact Cartesian products with **arbitrarily many factors**. The parameters must remain fixed: allowing `epsilon -> 0`, for example, is a different assertion and does not give a uniform CFS bound.

## 1. Deterministic charging lemma

For an integer `b >= 0`, call `v` a private neighbor of `u` relative to `T` if

\[
 v\notin \{u\}\cup T,\quad uv\in E(G),\quad wv\notin E(G)\ \text{for every }w\in T.
\]

Suppose every vertex `u` and every `T subset V(G)\{u}` of size at most `b` have at least `q` private neighbors. Consider **any edge cover** by paired pieces with pairings `M_i` and sparse pieces satisfying (2), with total support size `L`. Write `D=sum_i D(H_i,M_i)` over the paired pieces. Then

\[
 q\left(n-{L\over b+1}\right)_+
 \le D+L+2K L n^{1-\gamma}. \tag{4}
\]

Here `(x)_+=max(x,0)`. To prove this, for each vertex `u` let `t(u)` be the number of paired-piece supports containing it. Since `sum_u t(u) <= L`, at least `(n-L/(b+1))_+` vertices have `t(u)<=b`. Call them light. For a light `u`, let `T_u` consist of all its partners in the paired pieces in which it is matched. It has size at most `b`, even when partners repeat. There are at least `q` private ordered edges `(u,v)` for this `T_u`.

Assign each such ordered edge to any covering piece containing its underlying edge; this is possible even if the cover has overlaps. Count the assigned ordered edges as follows.

* If assigned to a sparse piece, there are at most two ordered edges per underlying edge. The total is at most `2K sum_sparse |S_i|^(2-epsilon) <= 2K L n^(1-gamma)`. The last inequality follows from `|S_i| <= n` and `1-gamma=max(1-epsilon,0)`; it also holds when `epsilon>1`.
* If assigned to a paired piece and `u` is its unmatched vertex, there are at most `|S_i|-1` such ordered edges in that piece. Summing over pieces costs at most `L`.
* Otherwise, `u` has a partner `w` in the assigned piece. By definition `w in T_u`, so `v != w` and `wv` is absent from **the host graph**, hence also from that piece, while `uv` is present. Thus the discrepancy entry indexed by `(piece, {u,w}, v)` is present. This charging is injective: for one pair and one external vertex, if exactly one endpoint is adjacent to the external vertex, only that endpoint can yield an assigned ordered edge. Hence this case contributes at most `D`.

Adding these three bounds proves (4). In particular, it is unnecessary to first edit a near-twin piece into an exact blowup, and unmatched vertices and edges internal to pairs cause no hidden error: unmatched vertices are explicitly charged, and the private-neighbor definition excludes a partner from `v`.

## 2. Random private neighborhoods and the logarithmic bound

Let `gamma=min(epsilon,1)` and fix `0 < delta < gamma`. Set

\[
 b=\left\lfloor(\gamma-\delta/2)\log_2 n\right\rfloor,
 \qquad q=n2^{-(b+3)}. \tag{5}
\]

For a fixed vertex `u` and set `T` of size `k<=b`, the number of private neighbors is binomial with parameters `n-1-k` and `2^{-(k+1)}`: the relevant edge indicators for different candidate vertices outside `T union {u}` are disjoint. For large `n` its mean is at least `n 2^{-(b+2)} = 2q`. The Chernoff bound gives failure probability at most

\[
 \exp[-n2^{-(b+5)}].
\]

There are at most `(b+1)n^(b+1)` choices of `(u,T)`. Since `b <= (gamma-delta/2)log_2 n` and `gamma<=1`, the exponent is at least `n^(delta/2)/32`; this dominates `O((log n)^2)`, the logarithm of the number of choices. The private-neighbor property therefore holds with probability `1-o(1)`, **simultaneously for all possible adaptive choices of the partner sets**.

Assume this property, and suppose a cover as in Theorem 1 has `L < (gamma-delta)n log_2 n`. Because `b+1 > (gamma-delta/2)log_2 n`, the number of light vertices is at least

\[
 \left(1-{\gamma-\delta\over\gamma-\delta/2}\right)n
 ={\delta\over 2\gamma-\delta}n.
\]

Since `q >= n^(1-gamma+delta/2)/8`, the left side of (4) is at least

\[
 {\delta\over 8(2\gamma-\delta)}n^{2-\gamma+\delta/2}.
\]

On the other hand `D<=dL`, and the right side of (4) is

\[
 (d+1)L+2KL n^{1-\gamma}
 =O_{d,K,\gamma}(n^{2-\gamma}\log n),
\]

contradicting the preceding lower bound for all sufficiently large `n`. This proves Theorem 1. Its probability statement applies simultaneously to **all** choices of pieces, supports, pairings, and the cover: the only random event used is the uniform private-neighbor property.

Also, a Chernoff bound and a union bound give `delta(G(n,1/2)) >= n/3` with probability `1-o(1)`. By the CFS minimum-degree theorem, every such graph has a partition into `O(n)` cycles and singleton edges (the constant is absolute for the fraction `1/3`). Thus there are obstructing graphs that satisfy the desired conclusion of Erdős 184. This is an obstruction to the proposed structural *certificate*, not to the conjecture. The minimum-degree theorem is stated in `/corpus/src/1310.0632/1310.0632.tex`, Theorem `EGlargemin`; it is distinct from the CFS local-sparsity theorem.

## 3. Arbitrarily many Cartesian factors, and variable fibers

The obstruction survives a generous Cartesian-product extension, including Hamming products. Consider a graph `H` on a full grid `X_1 x ... x X_r`, with `s=product_j |X_j|` vertices, whose edges may be **any** edges changing exactly one coordinate. The graphs in different coordinate fibers need not be identical. Discard coordinates of size 1. Call a coordinate *large* if `|X_j|>sqrt(s)`. There is at most one. If there is a large coordinate, require each of its fibers separately to be either a paired piece satisfying (1) or a sparse piece satisfying (2), with the same fixed parameters `d,K,epsilon`. Impose **no restriction at all** on the small-coordinate fibers. The grid identification can be chosen independently and adaptively for each piece.

Let `R` consist of the small-coordinate edges. Since the number of nontrivial coordinates is at most `log_2 s`, and the complete graph on each small fiber has fewer than `|X_j|^2/2` edges,

\[
 |E(R)|\le {s\over2}\sum_{j\text{ small}}|X_j|
 \le {s^{3/2}\log_2 s\over2}\le 2s^{7/4}. \tag{6}
\]

The last inequality holds for `s>=1`, e.g. by `log_2 s <= 4s^(1/4)`. If a large coordinate exists, its fiber graphs have pairwise disjoint supports of total size exactly `s`. Their edges, together with `R`, partition `E(H)`. If none exists, `R=H`. Thus every such grid piece can be expanded into paired pieces and whole-support sparse pieces with total support at most `2s`, paired constant `d`, and sparse constants

\[
 K_0=\max(K,2),\qquad \epsilon_0=\min(\epsilon,1/4).
\]

Apply Theorem 1 to the expanded cover. For every fixed `0<delta<epsilon_0`, with probability `1-o(1)`, **every edge cover** by these grid pieces has total original support

\[
 L\ge {\epsilon_0-\delta\over2}\,n\log_2 n. \tag{7}
\]

This includes a full Cartesian product of any number of paired or locally sparse factors: every large-coordinate fiber is a copy of its corresponding factor. It even permits independently varying good large fibers and arbitrary edge deletions in small-coordinate directions. Equation (6) only asserts global edge sparsity of `R`; no false claim of hereditary sparsity or a CFS cycle partition for `R` is made. Using the *larger* globally sparse class is legitimate for the negative result.

The result does **not** rule out adding the independently proved fixed-minimum-degree class, other product operations, products with a large factor outside the prescribed classes, varying unbounded constants, or a new globally mixed mechanism. In particular, it does not allow arbitrary edge deletions from a large paired factor: `K_s` is paired-twin, and permitting all its edge-subgraphs would include every `s`-vertex graph and would not itself establish a linear cycle partition.

## 4. Verification

The inequalities are proved above. `Submission/PairedSparse184ObstructionVerify.py` provides finite checks of the charging map, repeated partners, unmatched vertices, overlapping covers, the product/grid expansion, and the support and edge counts. The run checked all 15,360 pairs of five-vertex graphs and near-perfect pairings; 500 overlapping random covers (including 1,637 discrepancy, 248 unmatched, and 9,431 sparse directed charges); and 26 full or variable-fiber grid examples. For one random graph on 256 vertices it computed the exact minimum private-neighbor counts `(105,37,8)` for `b=0,1,2`, respectively. All checks passed. These checks are falsification aids, not substitutes for the asymptotic probabilistic proof. No change was made to `Spec.lean`, and the open universal theorem and its disproof remain unproved here.
